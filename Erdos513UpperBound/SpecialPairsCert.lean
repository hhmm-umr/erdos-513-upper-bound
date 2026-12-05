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
public import Erdos513UpperBound.NonEqualStep
public import Erdos513UpperBound.TrigBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Special-Pair AM–GM Certificates and Unified Non-Equal Step Bound (Lemma 3B + Lemma 3)

Completes Lemma 3 for the 5 remaining small coprime pairs
$(1,2), (1,3), (1,4), (2,1), (2,3)$ via exact 7-term trigonometric AM–GM certificates
over dyadic partitions of the fundamental half-torus $[0, \pi] \times [0, 2\pi]$
(187 cells total), verified in pure-kernel fixed-point arithmetic at scale $S = 2^{36}$.
Combines with `NonEqualStep` to export the unified `non_equal_step_bound` and
`non_equal_step_bound_general` for all $p \ne q$.
-/

@[expose] public section

open scoped Real
open MeasureTheory Erdos513.TrigBounds Erdos513.NonEqualStep

namespace Erdos513.SpecialPairsCert

/-! ### 1. Balanced Binary Trees & Dyadic Grid Quantifiers -/

inductive BT (α : Type) where
  | leaf (v : α)
  | node (l r : BT α)
  deriving DecidableEq

def BT.of4 {α : Type} (a0 a1 a2 a3 : α) : BT α :=
  .node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3))

def BT.of4T {α : Type} (t0 t1 t2 t3 : BT α) : BT α :=
  .node (.node t0 t1) (.node t2 t3)

def BT.of8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : BT α :=
  .node (BT.of4 a0 a1 a2 a3) (BT.of4 a4 a5 a6 a7)

def BT.of8T {α : Type} (t0 t1 t2 t3 t4 t5 t6 t7 : BT α) : BT α :=
  .node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7))

def BT.mem {α : Type} (x : α) : BT α → Prop
  | .leaf v => x = v
  | .node l r => l.mem x ∨ r.mem x

def BT.all {α : Type} (p : α → Bool) : BT α → Bool
  | .leaf v => p v
  | .node l r => l.all p && r.all p

def BT.any {α : Type} (p : α → Bool) : BT α → Bool
  | .leaf v => p v
  | .node l r => l.any p || r.any p

lemma BT.all_iff {α : Type} {p : α → Bool} {t : BT α} :
    t.all p = true ↔ ∀ x, t.mem x → p x = true := by
  induction t with
  | leaf v => simp [BT.all, BT.mem]
  | node l r ihl ihr =>
    simp only [BT.all, BT.mem, Bool.and_eq_true, ihl, ihr]
    exact ⟨fun ⟨hl, hr⟩ x hx => hx.elim (hl x) (hr x),
      fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩

lemma BT.any_iff {α : Type} {p : α → Bool} {t : BT α} :
    t.any p = true ↔ ∃ x, t.mem x ∧ p x = true := by
  induction t with
  | leaf v => simp [BT.any, BT.mem]
  | node l r ihl ihr =>
    simp only [BT.any, BT.mem, Bool.or_eq_true, ihl, ihr]
    constructor
    · rintro (⟨x, hx, hp⟩ | ⟨x, hx, hp⟩)
      · exact ⟨x, Or.inl hx, hp⟩
      · exact ⟨x, Or.inr hx, hp⟩
    · rintro ⟨x, hx | hx, hp⟩
      · exact Or.inl ⟨x, hx, hp⟩
      · exact Or.inr ⟨x, hx, hp⟩

/-- Balanced binary universal quantifier over $[base, base + 2^d)$ of recursion depth $d$. -/
def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f => allPow2 d base f && allPow2 d (base + 2 ^ d) f

lemma allPow2_iff : ∀ (d base : ℕ) (f : ℕ → Bool),
    allPow2 d base f = true ↔ ∀ i, base ≤ i → i < base + 2 ^ d → f i = true := by
  intro d
  induction d with
  | zero =>
    intro base f
    simp only [allPow2, pow_zero]
    exact ⟨fun h i h1 h2 => by
        have heq : i = base := by omega
        rw [heq]; exact h,
      fun h => h base le_rfl (by omega)⟩
  | succ d ih =>
    intro base f
    simp only [allPow2, Bool.and_eq_true, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    constructor
    · rintro ⟨hl, hr⟩ i h1 h2
      by_cases hmid : i < base + 2 ^ d
      · exact hl i h1 hmid
      · exact hr i (by omega) (by omega)
    · intro h
      exact ⟨fun i h1 h2 => h i h1 (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

/-! ### 2. Exact 7-Term Trigonometric Expansion and Subinterval AM–GM Enclosures -/

/-- Interval 7-tuple enclosing $(A_0, A_1, B_1, A_2, B_2, A_{12}, B_{12})$. -/
structure CellIv7 where
  c0 : Iv
  c1 : Iv
  s1 : Iv
  c2 : Iv
  s2 : Iv
  c12 : Iv
  s12 : Iv
  deriving DecidableEq

def CellIv7.add (a b : CellIv7) : CellIv7 :=
  ⟨a.c0.add b.c0, a.c1.add b.c1, a.s1.add b.s1, a.c2.add b.c2, a.s2.add b.s2,
    a.c12.add b.c12, a.s12.add b.s12⟩

def CellIv7.scaleQ (num den : ℤ) (a : CellIv7) : CellIv7 :=
  ⟨a.c0.scaleQ num den, a.c1.scaleQ num den, a.s1.scaleQ num den, a.c2.scaleQ num den,
    a.s2.scaleQ num den, a.c12.scaleQ num den, a.s12.scaleQ num den⟩

def CellIv7.mem7 (a : CellIv7) (v0 v1 w1 v2 w2 v12 w12 : ℝ) : Prop :=
  a.c0.mem v0 ∧ a.c1.mem v1 ∧ a.s1.mem w1 ∧ a.c2.mem v2 ∧ a.s2.mem w2 ∧
    a.c12.mem v12 ∧ a.s12.mem w12

lemma CellIv7.mem7_add {a b : CellIv7} {v0 v1 w1 v2 w2 v12 w12 u0 u1 x1 u2 x2 u12 x12 : ℝ}
    (ha : a.mem7 v0 v1 w1 v2 w2 v12 w12) (hb : b.mem7 u0 u1 x1 u2 x2 u12 x12) :
    (a.add b).mem7 (v0 + u0) (v1 + u1) (w1 + x1) (v2 + u2) (w2 + x2) (v12 + u12) (w12 + x12) :=
  ⟨Iv.mem_add ha.1 hb.1, Iv.mem_add ha.2.1 hb.2.1, Iv.mem_add ha.2.2.1 hb.2.2.1,
   Iv.mem_add ha.2.2.2.1 hb.2.2.2.1, Iv.mem_add ha.2.2.2.2.1 hb.2.2.2.2.1,
   Iv.mem_add ha.2.2.2.2.2.1 hb.2.2.2.2.2.1, Iv.mem_add ha.2.2.2.2.2.2 hb.2.2.2.2.2.2⟩

lemma CellIv7.mem7_scaleQ {num den : ℤ} (hden : 0 < den) {a : CellIv7}
    {v0 v1 w1 v2 w2 v12 w12 : ℝ} (ha : a.mem7 v0 v1 w1 v2 w2 v12 w12) :
    let q : ℝ := (num : ℝ) / (den : ℝ)
    (a.scaleQ num den).mem7 (q * v0) (q * v1) (q * w1) (q * v2) (q * w2) (q * v12) (q * w12) :=
  ⟨Iv.mem_scaleQ hden ha.1, Iv.mem_scaleQ hden ha.2.1, Iv.mem_scaleQ hden ha.2.2.1,
   Iv.mem_scaleQ hden ha.2.2.2.1, Iv.mem_scaleQ hden ha.2.2.2.2.1,
   Iv.mem_scaleQ hden ha.2.2.2.2.2.1, Iv.mem_scaleQ hden ha.2.2.2.2.2.2⟩

private lemma norm_sq_add4 (z1 z2 z3 z4 : ℂ) :
    ‖z1 + z2 + z3 + z4‖ ^ 2 =
      ‖z1‖ ^ 2 + ‖z2‖ ^ 2 + ‖z3‖ ^ 2 + ‖z4‖ ^ 2 +
      2 * (z1 * starRingEnd ℂ z2).re +
      2 * (z3 * starRingEnd ℂ z1).re +
      2 * (z3 * starRingEnd ℂ z2).re +
      2 * (z4 * starRingEnd ℂ z1).re +
      2 * (z4 * starRingEnd ℂ z2).re +
      2 * (z3 * starRingEnd ℂ z4).re := by
  have hns : ∀ w : ℂ, (w * starRingEnd ℂ w).re = ‖w‖ ^ 2 := fun w => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsym : ∀ a b : ℂ, (a * starRingEnd ℂ b).re = (b * starRingEnd ℂ a).re := fun a b => by
    have := Complex.conj_re (a * starRingEnd ℂ b)
    simp only [map_mul, Complex.conj_conj, mul_comm] at this
    exact this.symm
  have h0 := hns (z1 + z2 + z3 + z4)
  simp only [map_add, add_mul, mul_add, Complex.add_re, hns] at h0
  rw [← h0]
  have h12 := hsym z2 z1
  have h13 := hsym z1 z3
  have h23 := hsym z2 z3
  have h14 := hsym z1 z4
  have h24 := hsym z2 z4
  have h43 := hsym z4 z3
  linarith

private lemma norm_sq_Tparam_eq {u w : ℝ} (hw : w ≠ 0) (p q : ℕ) (φ₁ φ₂ t : ℝ) :
    ‖Tparam u w p q φ₁ φ₂ t‖ ^ 2 =
      (2 * u ^ 2 + w ^ 2 + w⁻¹ ^ 2) +
      2 * u ^ 2 * Real.cos (((q : ℤ) : ℝ) * t) +
      (2 * w * u * (Real.cos (((p : ℤ) : ℝ) * t) + Real.cos ((((p + q : ℕ) : ℤ) : ℝ) * t))) * Real.cos φ₁ +
      (-2 * w * u * (Real.sin (((p : ℤ) : ℝ) * t) + Real.sin ((((p + q : ℕ) : ℤ) : ℝ) * t))) * Real.sin φ₁ +
      (2 * w⁻¹ * u * (Real.cos (((-(p : ℤ)) : ℝ) * t) + Real.cos ((((q : ℤ) - (p : ℤ)) : ℝ) * t))) * Real.cos φ₂ +
      (-2 * w⁻¹ * u * (Real.sin (((-(p : ℤ)) : ℝ) * t) + Real.sin ((((q : ℤ) - (p : ℤ)) : ℝ) * t))) * Real.sin φ₂ +
      (2 * Real.cos (((2 * (p : ℤ)) : ℝ) * t)) * Real.cos (φ₁ - φ₂) +
      (-2 * Real.sin (((2 * (p : ℤ)) : ℝ) * t)) * Real.sin (φ₁ - φ₂) := by
  let z1 : ℂ := (u : ℂ)
  let z2 : ℂ := (u : ℂ) * Complex.exp (-(q : ℂ) * (t : ℂ) * Complex.I)
  let z3 : ℂ := (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I)
  let z4 : ℂ := (w⁻¹ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) * Complex.exp (-(p : ℂ) * (t : ℂ) * Complex.I)
  have hT : Tparam u w p q φ₁ φ₂ t = z1 + z2 + z3 + z4 := by
    unfold Tparam; dsimp [z1, z2, z3, z4]; ring
  rw [hT, norm_sq_add4]
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hre_exp : ∀ (a : ℝ) (θ : ℝ),
      ((a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = a * Real.cos θ := by
    intro a θ
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
  have hconj_exp : ∀ x : ℝ, starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I)) =
      Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_conj]; congr 1; simp
  have hz1 : ‖z1‖ ^ 2 = u ^ 2 := by dsimp [z1]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hz2 : ‖z2‖ ^ 2 = u ^ 2 := by
    dsimp [z2]
    have hq : -(q : ℂ) * (t : ℂ) * Complex.I = (((-(q : ℝ) * t : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one, sq_abs]
  have hz3 : ‖z3‖ ^ 2 = w ^ 2 := by
    dsimp [z3]
    have hp : (p : ℂ) * (t : ℂ) * Complex.I = ((((p : ℝ) * t : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, hnorm_exp,
      mul_one, mul_one, sq_abs]
  have hz4 : ‖z4‖ ^ 2 = w⁻¹ ^ 2 := by
    dsimp [z4]
    have hp : -(p : ℂ) * (t : ℂ) * Complex.I = (((-(p : ℝ) * t : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hp, ← Complex.ofReal_inv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hnorm_exp, hnorm_exp, mul_one, mul_one, sq_abs]
  have hc12 : (z1 * starRingEnd ℂ z2).re = u ^ 2 * Real.cos ((q : ℝ) * t) := by
    dsimp [z1, z2]
    have hq : -(q : ℂ) * (t : ℂ) * Complex.I = (((-(q : ℝ) * t : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hq, map_mul, Complex.conj_ofReal, hconj_exp]
    have heq : (u : ℂ) * ((u : ℂ) * Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I)) =
        ((u ^ 2 : ℝ) : ℂ) * Complex.exp ((((q : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring_nf
    rw [heq, hre_exp]
  have hc31 : (z3 * starRingEnd ℂ z1).re = w * u * Real.cos (φ₁ + (p : ℝ) * t) := by
    dsimp [z3, z1]
    rw [Complex.conj_ofReal]
    have heq : (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) *
        Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) * (u : ℂ) =
        ((w * u : ℝ) : ℂ) * Complex.exp (((φ₁ + (p : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      have : Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) =
          Complex.exp (((φ₁ + (p : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_assoc (w : ℂ), this]; push_cast; ring
    rw [heq, hre_exp]
  have hc32 : (z3 * starRingEnd ℂ z2).re = w * u * Real.cos (φ₁ + ((p : ℝ) + (q : ℝ)) * t) := by
    dsimp [z3, z2]
    have hq : -(q : ℂ) * (t : ℂ) * Complex.I = (((-(q : ℝ) * t : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hq, map_mul, Complex.conj_ofReal, hconj_exp]
    have heq : (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) *
        Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) *
        ((u : ℂ) * Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I)) =
        ((w * u : ℝ) : ℂ) * Complex.exp (((φ₁ + ((p : ℝ) + (q : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      have h1 : Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) *
          Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((φ₁ + ((p : ℝ) + (q : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc
        (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) *
            Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) *
            ((u : ℂ) * Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I))
          = ((w * u : ℝ) : ℂ) * (Complex.exp ((φ₁ : ℂ) * Complex.I) *
              Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) *
              Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
        _ = _ := by rw [h1]
    rw [heq, hre_exp]
  have hc41 : (z4 * starRingEnd ℂ z1).re = w⁻¹ * u * Real.cos (φ₂ + (-(p : ℝ)) * t) := by
    dsimp [z4, z1]
    rw [Complex.conj_ofReal, ← Complex.ofReal_inv]
    have heq : ((w⁻¹ : ℝ) : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) *
        Complex.exp (-(p : ℂ) * (t : ℂ) * Complex.I) * (u : ℂ) =
        ((w⁻¹ * u : ℝ) : ℂ) * Complex.exp (((φ₂ + (-(p : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      have : Complex.exp ((φ₂ : ℂ) * Complex.I) * Complex.exp (-(p : ℂ) * (t : ℂ) * Complex.I) =
          Complex.exp (((φ₂ + (-(p : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_assoc ((w⁻¹ : ℝ) : ℂ), this]; push_cast; ring
    rw [heq, hre_exp]
  have hc42 : (z4 * starRingEnd ℂ z2).re = w⁻¹ * u * Real.cos (φ₂ + ((q : ℝ) - (p : ℝ)) * t) := by
    dsimp [z4, z2]
    have hq : -(q : ℂ) * (t : ℂ) * Complex.I = (((-(q : ℝ) * t : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hq, map_mul, Complex.conj_ofReal, hconj_exp, ← Complex.ofReal_inv]
    have heq : ((w⁻¹ : ℝ) : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) *
        Complex.exp (-(p : ℂ) * (t : ℂ) * Complex.I) *
        ((u : ℂ) * Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I)) =
        ((w⁻¹ * u : ℝ) : ℂ) * Complex.exp (((φ₂ + ((q : ℝ) - (p : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      have h1 : Complex.exp ((φ₂ : ℂ) * Complex.I) * Complex.exp (-(p : ℂ) * (t : ℂ) * Complex.I) *
          Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((φ₂ + ((q : ℝ) - (p : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc
        ((w⁻¹ : ℝ) : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) *
            Complex.exp (-(p : ℂ) * (t : ℂ) * Complex.I) *
            ((u : ℂ) * Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I))
          = ((w⁻¹ * u : ℝ) : ℂ) * (Complex.exp ((φ₂ : ℂ) * Complex.I) *
              Complex.exp (-(p : ℂ) * (t : ℂ) * Complex.I) *
              Complex.exp (((-(-(q : ℝ) * t) : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
        _ = _ := by rw [h1]
    rw [heq, hre_exp]
  have hc34 : (z3 * starRingEnd ℂ z4).re = Real.cos ((φ₁ - φ₂) + (2 * (p : ℝ)) * t) := by
    dsimp [z3, z4]
    have hp : -(p : ℂ) * (t : ℂ) * Complex.I = (((-(p : ℝ) * t : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hp, ← Complex.ofReal_inv, map_mul, map_mul, Complex.conj_ofReal, hconj_exp, hconj_exp]
    have heq : (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) *
        Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) *
        (((w⁻¹ : ℝ) : ℂ) * Complex.exp (((-φ₂ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(-(p : ℝ) * t) : ℝ) : ℂ) * Complex.I)) =
        ((1 : ℝ) : ℂ) * Complex.exp ((((φ₁ - φ₂) + (2 * (p : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      have hw1 : (w : ℂ) * ((w⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hw, Complex.ofReal_one]
      have h1 : Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) *
          Complex.exp (((-φ₂ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(-(p : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((((φ₁ - φ₂) + (2 * (p : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc
        (w : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) *
            Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) *
            (((w⁻¹ : ℝ) : ℂ) * Complex.exp (((-φ₂ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-(-(p : ℝ) * t) : ℝ) : ℂ) * Complex.I))
          = ((w : ℂ) * ((w⁻¹ : ℝ) : ℂ)) *
              (Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * (t : ℂ) * Complex.I) *
               Complex.exp (((-φ₂ : ℝ) : ℂ) * Complex.I) *
               Complex.exp (((-(-(p : ℝ) * t) : ℝ) : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [hw1, h1, Complex.ofReal_one]
    rw [heq, hre_exp, one_mul]
  rw [hz1, hz2, hz3, hz4, hc12, hc31, hc32, hc41, hc42, hc34]
  rw [Real.cos_add φ₁, Real.cos_add φ₁, Real.cos_add φ₂, Real.cos_add φ₂, Real.cos_add (φ₁ - φ₂)]
  push_cast
  ring

def subintIv7 (p q : ℕ) (uN uD wN wD : ℤ) (M m : ℕ) : CellIv7 :=
  let c0_num := 2 * uN * uN * wD * wD * wN * wN +
                wN * wN * wN * wN * uD * uD +
                wD * wD * wD * wD * uD * uD
  let c0_den := uD * uD * wD * wD * wN * wN
  let ieq := intExpIv (q : ℤ) M m
  let iep := intExpIv (p : ℤ) M m
  let iepq := intExpIv ((p + q : ℕ) : ℤ) M m
  let iemp := intExpIv (-(p : ℤ)) M m
  let ieqm := intExpIv ((q : ℤ) - (p : ℤ)) M m
  let ie2p := intExpIv (2 * (p : ℤ)) M m
  { c0 := (Iv.constQ c0_num (c0_den * (M : ℤ))).add (ieq.1.scaleQ (2 * uN * uN) (uD * uD))
    c1 := (iep.1.add iepq.1).scaleQ (2 * wN * uN) (wD * uD)
    s1 := ((iep.2.add iepq.2).scaleQ (2 * wN * uN) (wD * uD)).neg
    c2 := (iemp.1.add ieqm.1).scaleQ (2 * wD * uN) (wN * uD)
    s2 := ((iemp.2.add ieqm.2).scaleQ (2 * wD * uN) (wN * uD)).neg
    c12 := ie2p.1.scaleQ 2 1
    s12 := (ie2p.2.scaleQ 2 1).neg }

def buildIntTree (p q : ℕ) (uN uD wN wD : ℤ) (M : ℕ) : ℕ → ℕ → BT CellIv7
  | 0, base => .leaf (subintIv7 p q uN uD wN wD M base)
  | d + 1, base => .node (buildIntTree p q uN uD wN wD M d base)
                         (buildIntTree p q uN uD wN wD M d (base + 2 ^ d))

def zipAccum (M : ℕ) : BT CellIv7 → BT ℤ → Option CellIv7
  | .leaf iv, .leaf r =>
      if 0 < r then
        let s := iv.scaleQ 500 r
        some ⟨s.c0.add (Iv.constQ r (2000 * (M : ℤ))), s.c1, s.s1, s.c2, s.s2, s.c12, s.s12⟩
      else none
  | .node il ir, .node rl rr =>
      match zipAccum M il rl, zipAccum M ir rr with
      | some a, some b => some (a.add b)
      | _, _ => none
  | _, _ => none

private lemma subint_amgm_bound {p q M m : ℕ} {uN uD wN wD r : ℤ}
    (huN : 0 < uN) (huD : 0 < uD) (hwN : 0 < wN) (hwD : 0 < wD)
    (hM_pos : 0 < M) (hM_div : M ∣ 128) (hr_pos : 0 < r) :
    let u : ℝ := (uN : ℝ) / (uD : ℝ)
    let w : ℝ := (wN : ℝ) / (wD : ℝ)
    let a : ℝ := 2 * Real.pi * (m : ℝ) / (M : ℝ)
    let b : ℝ := 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (M : ℝ)
    let s := (subintIv7 p q uN uD wN wD M m).scaleQ 500 r
    let acc : CellIv7 := ⟨s.c0.add (Iv.constQ r (2000 * (M : ℤ))),
      s.c1, s.s1, s.c2, s.s2, s.c12, s.s12⟩
    ∃ A0 A1 B1 A2 B2 A12 B12 : ℝ,
      acc.mem7 A0 A1 B1 A2 B2 A12 B12 ∧
      ∀ φ₁ φ₂ : ℝ,
        (1 / (2 * Real.pi)) * ∫ t in a..b, ‖Tparam u w p q φ₁ φ₂ t‖ ≤
          A0 + A1 * Real.cos φ₁ + B1 * Real.sin φ₁ +
          A2 * Real.cos φ₂ + B2 * Real.sin φ₂ +
          A12 * Real.cos (φ₁ - φ₂) + B12 * Real.sin (φ₁ - φ₂) := by
  intro u w a b s acc
  have huD_R : (0 : ℝ) < (uD : ℝ) := by exact_mod_cast huD
  have hwN_R : (0 : ℝ) < (wN : ℝ) := by exact_mod_cast hwN
  have hwD_R : (0 : ℝ) < (wD : ℝ) := by exact_mod_cast hwD
  have hw_pos : 0 < w := div_pos hwN_R hwD_R
  have hM_R : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hr_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]; push_cast
    exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hM_R)
  have hlen : b - a = 2 * Real.pi / (M : ℝ) := by
    dsimp [a, b]; push_cast; field_simp; ring
  let Icos : ℤ → ℝ := fun k => (1 / (2 * Real.pi)) * ∫ t in a..b, Real.cos ((k : ℝ) * t)
  let Isin : ℤ → ℝ := fun k => (1 / (2 * Real.pi)) * ∫ t in a..b, Real.sin ((k : ℝ) * t)
  let C0 : ℝ := (2 * u ^ 2 + w ^ 2 + w⁻¹ ^ 2) / (M : ℝ) + 2 * u ^ 2 * Icos (q : ℤ)
  let C1 : ℝ := 2 * w * u * (Icos (p : ℤ) + Icos ((p + q : ℕ) : ℤ))
  let S1 : ℝ := -(2 * w * u * (Isin (p : ℤ) + Isin ((p + q : ℕ) : ℤ)))
  let C2 : ℝ := 2 * w⁻¹ * u * (Icos (-(p : ℤ)) + Icos ((q : ℤ) - (p : ℤ)))
  let S2 : ℝ := -(2 * w⁻¹ * u * (Isin (-(p : ℤ)) + Isin ((q : ℤ) - (p : ℤ))))
  let C12 : ℝ := 2 * Icos (2 * (p : ℤ))
  let S12 : ℝ := -(2 * Isin (2 * (p : ℤ)))
  have hsub_mem : (subintIv7 p q uN uD wN wD M m).mem7 C0 C1 S1 C2 S2 C12 S12 := by
    have heq := intExpIv_mem (q : ℤ) hM_pos hM_div m
    have hep := intExpIv_mem (p : ℤ) hM_pos hM_div m
    have hepq := intExpIv_mem ((p + q : ℕ) : ℤ) hM_pos hM_div m
    have hemp := intExpIv_mem (-(p : ℤ)) hM_pos hM_div m
    have heqm := intExpIv_mem ((q : ℤ) - (p : ℤ)) hM_pos hM_div m
    have he2p := intExpIv_mem (2 * (p : ℤ)) hM_pos hM_div m
    have hd_c0 : 0 < (uD * uD * wD * wD * wN * wN) * (M : ℤ) := by positivity
    have hd_u2 : 0 < uD * uD := by positivity
    have hd_wu : 0 < wD * uD := by positivity
    have hd_wiu : 0 < wN * uD := by positivity
    have hc0_const : (2 * u ^ 2 + w ^ 2 + w⁻¹ ^ 2) / (M : ℝ) =
        ((2 * uN * uN * wD * wD * wN * wN + wN * wN * wN * wN * uD * uD +
          wD * wD * wD * wD * uD * uD : ℤ) : ℝ) /
        (((uD * uD * wD * wD * wN * wN) * (M : ℤ) : ℤ) : ℝ) := by
      dsimp [u, w]; push_cast; field_simp
    have h2u2 : 2 * u ^ 2 = ((2 * uN * uN : ℤ) : ℝ) / ((uD * uD : ℤ) : ℝ) := by
      dsimp [u]; push_cast; field_simp
    have h2wu : 2 * w * u = ((2 * wN * uN : ℤ) : ℝ) / ((wD * uD : ℤ) : ℝ) := by
      dsimp [u, w]; push_cast; field_simp
    have h2wiu : 2 * w⁻¹ * u = ((2 * wD * uN : ℤ) : ℝ) / ((wN * uD : ℤ) : ℝ) := by
      dsimp [u, w]; push_cast; field_simp
    unfold subintIv7 CellIv7.mem7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [C0]; rw [hc0_const, h2u2]
      exact Iv.mem_add (Iv.mem_constQ hd_c0) (Iv.mem_scaleQ hd_u2 heq.1)
    · dsimp [C1]; rw [h2wu]
      exact Iv.mem_scaleQ hd_wu (Iv.mem_add hep.1 hepq.1)
    · dsimp [S1]; rw [h2wu]
      exact Iv.mem_neg (Iv.mem_scaleQ hd_wu (Iv.mem_add hep.2 hepq.2))
    · dsimp [C2]; rw [h2wiu]
      exact Iv.mem_scaleQ hd_wiu (Iv.mem_add hemp.1 heqm.1)
    · dsimp [S2]; rw [h2wiu]
      exact Iv.mem_neg (Iv.mem_scaleQ hd_wiu (Iv.mem_add hemp.2 heqm.2))
    · dsimp [C12]
      have h2 : (2 : ℝ) = ((2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) := by norm_num
      rw [h2]; exact Iv.mem_scaleQ (by decide) he2p.1
    · dsimp [S12]
      have h2 : (2 : ℝ) = ((2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) := by norm_num
      rw [h2]; exact Iv.mem_neg (Iv.mem_scaleQ (by decide) he2p.2)
  let scale : ℝ := (500 : ℝ) / (r : ℝ)
  let rReal : ℝ := (r : ℝ) / 1000
  have hrReal_pos : 0 < rReal := by dsimp [rReal]; positivity
  refine ⟨scale * C0 + (r : ℝ) / ((2000 * (M : ℤ) : ℤ) : ℝ),
    scale * C1, scale * S1, scale * C2, scale * S2, scale * C12, scale * S12, ?_, ?_⟩
  · have hs := CellIv7.mem7_scaleQ (num := 500) hr_pos hsub_mem
    have hconst : (Iv.constQ r (2000 * (M : ℤ))).mem ((r : ℝ) / ((2000 * (M : ℤ) : ℤ) : ℝ)) :=
      Iv.mem_constQ (by positivity)
    exact ⟨Iv.mem_add hs.1 hconst, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  · intro φ₁ φ₂
    have hcontT := continuous_Tparam u w p q φ₁ φ₂
    have hiA : IntervalIntegrable
        (fun t : ℝ => ‖Tparam u w p q φ₁ φ₂ t‖ ^ 2 / (2 * rReal)) volume a b :=
      ((hcontT.norm.pow 2).div_const (2 * rReal)).intervalIntegrable a b
    have hamgm : (1 / (2 * Real.pi)) * ∫ t in a..b, ‖Tparam u w p q φ₁ φ₂ t‖ ≤
        (1 / (2 * Real.pi)) * ∫ t in a..b, (‖Tparam u w p q φ₁ φ₂ t‖ ^ 2 / (2 * rReal) + rReal / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine intervalIntegral.integral_mono_on hab (hcontT.norm.intervalIntegrable a b)
        (hiA.add (continuous_const.intervalIntegrable a b)) ?_
      intro t _
      have hsq : 0 ≤ (‖Tparam u w p q φ₁ φ₂ t‖ - rReal) ^ 2 := sq_nonneg _
      have h2r : 0 < 2 * rReal := by positivity
      have hkey : ‖Tparam u w p q φ₁ φ₂ t‖ * (2 * rReal) ≤
          ‖Tparam u w p q φ₁ φ₂ t‖ ^ 2 + rReal ^ 2 := by nlinarith
      have hdiv : ‖Tparam u w p q φ₁ φ₂ t‖ ≤ (‖Tparam u w p q φ₁ φ₂ t‖ ^ 2 + rReal ^ 2) / (2 * rReal) :=
        (le_div_iff₀ h2r).mpr hkey
      have heq : (‖Tparam u w p q φ₁ φ₂ t‖ ^ 2 + rReal ^ 2) / (2 * rReal) =
          ‖Tparam u w p q φ₁ φ₂ t‖ ^ 2 / (2 * rReal) + rReal / 2 := by field_simp
      linarith
    refine hamgm.trans_eq ?_
    rw [intervalIntegral.integral_add hiA (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hscale_eq : 1 / (2 * rReal) = scale := by dsimp [scale, rReal]; field_simp; ring
    have hrterm : (1 / (2 * Real.pi)) * (2 * Real.pi / (M : ℝ) * (rReal / 2)) =
        (r : ℝ) / ((2000 * (M : ℤ) : ℤ) : ℝ) := by
      dsimp [rReal]; push_cast; field_simp; ring
    have hsq_int : (1 / (2 * Real.pi)) * ∫ t in a..b, ‖Tparam u w p q φ₁ φ₂ t‖ ^ 2 =
        C0 + C1 * Real.cos φ₁ + S1 * Real.sin φ₁ +
        C2 * Real.cos φ₂ + S2 * Real.sin φ₂ +
        C12 * Real.cos (φ₁ - φ₂) + S12 * Real.sin (φ₁ - φ₂) := by
      have hfun : (fun t : ℝ => ‖Tparam u w p q φ₁ φ₂ t‖ ^ 2) = fun t : ℝ =>
          (2 * u ^ 2 + w ^ 2 + w⁻¹ ^ 2) +
          2 * u ^ 2 * Real.cos (((q : ℤ) : ℝ) * t) +
          (2 * w * u * (Real.cos (((p : ℤ) : ℝ) * t) + Real.cos ((((p + q : ℕ) : ℤ) : ℝ) * t))) * Real.cos φ₁ +
          (-2 * w * u * (Real.sin (((p : ℤ) : ℝ) * t) + Real.sin ((((p + q : ℕ) : ℤ) : ℝ) * t))) * Real.sin φ₁ +
          (2 * w⁻¹ * u * (Real.cos (((-(p : ℤ) : ℤ) : ℝ) * t) + Real.cos ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * t))) * Real.cos φ₂ +
          (-2 * w⁻¹ * u * (Real.sin (((-(p : ℤ) : ℤ) : ℝ) * t) + Real.sin ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * t))) * Real.sin φ₂ +
          (2 * Real.cos (((2 * (p : ℤ) : ℤ) : ℝ) * t)) * Real.cos (φ₁ - φ₂) +
          (-2 * Real.sin (((2 * (p : ℤ) : ℤ) : ℝ) * t)) * Real.sin (φ₁ - φ₂) := by
        ext t
        have h := norm_sq_Tparam_eq (u := u) hw_pos.ne' p q φ₁ φ₂ t
        simp only [Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at h ⊢
        exact h
      rw [hfun]
      have hci : ∀ k : ℤ, IntervalIntegrable (fun t : ℝ => Real.cos ((k : ℝ) * t)) volume a b :=
        fun k => (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
      have hsi : ∀ k : ℤ, IntervalIntegrable (fun t : ℝ => Real.sin ((k : ℝ) * t)) volume a b :=
        fun k => (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
      have hc0i : IntervalIntegrable (fun _ : ℝ => 2 * u ^ 2 + w ^ 2 + w⁻¹ ^ 2) volume a b :=
        continuous_const.intervalIntegrable a b
      have hi1 := (hci (q : ℤ)).const_mul (2 * u ^ 2)
      have hi2 := (((hci (p : ℤ)).add (hci ((p + q : ℕ) : ℤ))).const_mul (2 * w * u)).mul_const (Real.cos φ₁)
      have hi3 := (((hsi (p : ℤ)).add (hsi ((p + q : ℕ) : ℤ))).const_mul (-2 * w * u)).mul_const (Real.sin φ₁)
      have hi4 := (((hci (-(p : ℤ))).add (hci ((q : ℤ) - (p : ℤ)))).const_mul (2 * w⁻¹ * u)).mul_const (Real.cos φ₂)
      have hi5 := (((hsi (-(p : ℤ))).add (hsi ((q : ℤ) - (p : ℤ)))).const_mul (-2 * w⁻¹ * u)).mul_const (Real.sin φ₂)
      have hi6 := ((hci (2 * (p : ℤ))).const_mul 2).mul_const (Real.cos (φ₁ - φ₂))
      have hi7 := ((hsi (2 * (p : ℤ))).const_mul (-2)).mul_const (Real.sin (φ₁ - φ₂))
      rw [intervalIntegral.integral_add (hc0i.add hi1 |>.add hi2 |>.add hi3 |>.add hi4 |>.add hi5 |>.add hi6) hi7,
        intervalIntegral.integral_add (hc0i.add hi1 |>.add hi2 |>.add hi3 |>.add hi4 |>.add hi5) hi6,
        intervalIntegral.integral_add (hc0i.add hi1 |>.add hi2 |>.add hi3 |>.add hi4) hi5,
        intervalIntegral.integral_add (hc0i.add hi1 |>.add hi2 |>.add hi3) hi4,
        intervalIntegral.integral_add (hc0i.add hi1 |>.add hi2) hi3,
        intervalIntegral.integral_add (hc0i.add hi1) hi2,
        intervalIntegral.integral_add hc0i hi1]
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add (hci (p : ℤ)) (hci ((p + q : ℕ) : ℤ)),
        intervalIntegral.integral_add (hsi (p : ℤ)) (hsi ((p + q : ℕ) : ℤ)),
        intervalIntegral.integral_add (hci (-(p : ℤ))) (hci ((q : ℤ) - (p : ℤ))),
        intervalIntegral.integral_add (hsi (-(p : ℤ))) (hsi ((q : ℤ) - (p : ℤ)))]
      dsimp only [C0, C1, S1, C2, S2, C12, S12, Icos, Isin]
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
      have hc0_done : 1 / (2 * Real.pi) * (2 * Real.pi / (M : ℝ) * (2 * u ^ 2 + w ^ 2 + w⁻¹ ^ 2)) =
          (2 * u ^ 2 + w ^ 2 + w⁻¹ ^ 2) / (M : ℝ) := by field_simp
      rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, hc0_done]
      ring
    have hsplit : 1 / (2 * Real.pi) *
        ((∫ t in a..b, ‖Tparam u w p q φ₁ φ₂ t‖ ^ 2) / (2 * rReal) +
          2 * Real.pi / (M : ℝ) * (rReal / 2)) =
        (1 / (2 * rReal)) * ((1 / (2 * Real.pi)) * ∫ t in a..b, ‖Tparam u w p q φ₁ φ₂ t‖ ^ 2) +
        (1 / (2 * Real.pi)) * (2 * Real.pi / (M : ℝ) * (rReal / 2)) := by ring
    rw [hsplit, hscale_eq, hsq_int, hrterm]
    ring

private lemma zipAccum_spec {p q M : ℕ} {uN uD wN wD : ℤ}
    (huN : 0 < uN) (huD : 0 < uD) (hwN : 0 < wN) (hwD : 0 < wD)
    (hM_pos : 0 < M) (hM_div : M ∣ 128) :
    ∀ (d base : ℕ) (rTree : BT ℤ) (acc : CellIv7),
      zipAccum M (buildIntTree p q uN uD wN wD M d base) rTree = some acc →
      ∃ A0 A1 B1 A2 B2 A12 B12 : ℝ,
        acc.mem7 A0 A1 B1 A2 B2 A12 B12 ∧
        ∀ φ₁ φ₂ : ℝ,
          (1 / (2 * Real.pi)) *
            ∫ t in (2 * Real.pi * (base : ℝ) / (M : ℝ))..
                   (2 * Real.pi * ((base + 2 ^ d : ℕ) : ℝ) / (M : ℝ)),
              ‖Tparam ((uN : ℝ) / (uD : ℝ)) ((wN : ℝ) / (wD : ℝ)) p q φ₁ φ₂ t‖ ≤
            A0 + A1 * Real.cos φ₁ + B1 * Real.sin φ₁ +
            A2 * Real.cos φ₂ + B2 * Real.sin φ₂ +
            A12 * Real.cos (φ₁ - φ₂) + B12 * Real.sin (φ₁ - φ₂) := by
  intro d
  induction d with
  | zero =>
    intro base rTree acc hzip
    cases rTree with
    | leaf r =>
      unfold buildIntTree zipAccum at hzip
      split_ifs at hzip with hr
      injection hzip with hacc
      rw [← hacc]
      simpa [pow_zero] using subint_amgm_bound (p := p) (q := q) (m := base)
        huN huD hwN hwD hM_pos hM_div hr
    | node _ _ => cases hzip
  | succ d ih =>
    intro base rTree acc hzip
    cases rTree with
    | leaf _ => cases hzip
    | node rl rr =>
      unfold buildIntTree zipAccum at hzip
      cases hl : zipAccum M (buildIntTree p q uN uD wN wD M d base) rl with
      | none => rw [hl] at hzip; cases hzip
      | some aL =>
        cases hr : zipAccum M (buildIntTree p q uN uD wN wD M d (base + 2 ^ d)) rr with
        | none => rw [hl, hr] at hzip; cases hzip
        | some aR =>
          rw [hl, hr] at hzip
          injection hzip with hacc
          obtain ⟨L0, L1, Lb1, L2, Lb2, L12, Lb12, hLm, hLb⟩ := ih base rl aL hl
          obtain ⟨R0, R1, Rb1, R2, Rb2, R12, Rb12, hRm, hRb⟩ := ih (base + 2 ^ d) rr aR hr
          refine ⟨L0 + R0, L1 + R1, Lb1 + Rb1, L2 + R2, Lb2 + Rb2, L12 + R12, Lb12 + Rb12, ?_, ?_⟩
          · rw [← hacc]
            exact CellIv7.mem7_add hLm hRm
          · intro φ₁ φ₂
            have hcont := (continuous_Tparam ((uN : ℝ) / (uD : ℝ)) ((wN : ℝ) / (wD : ℝ)) p q φ₁ φ₂).norm
            have hpow : base + 2 ^ (d + 1) = base + 2 ^ d + 2 ^ d := by ring
            rw [hpow]
            have hjoin := intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable (μ := volume) (2 * Real.pi * (base : ℝ) / (M : ℝ))
                (2 * Real.pi * ((base + 2 ^ d : ℕ) : ℝ) / (M : ℝ)))
              (hcont.intervalIntegrable (μ := volume) (2 * Real.pi * ((base + 2 ^ d : ℕ) : ℝ) / (M : ℝ))
                (2 * Real.pi * ((base + 2 ^ d + 2 ^ d : ℕ) : ℝ) / (M : ℝ)))
            rw [← hjoin, mul_add]
            have h1 := hLb φ₁ φ₂
            have h2 := hRb φ₁ φ₂
            linarith

/-! ### 3. Second-Order Taylor Upper Bound on a Dyadic Cell -/

/-- Witnessed hypotenuse bound: if $R \ge 0$ and $A_{\max}^2 + B_{\max}^2 \le R^2$,
then $|a \cos \theta + b \sin \theta| \le R / S$ for all $\theta \in \mathbb{R}$. -/
private lemma hypot_spec {A B : Iv} {a b : ℝ} {R : ℤ}
    (ha : A.mem a) (hb : B.mem b) (hR0 : 0 ≤ R)
    (hRsq : A.absHi * A.absHi + B.absHi * B.absHi ≤ R * R) (θ : ℝ) :
    |a * Real.cos θ + b * Real.sin θ| ≤ (R : ℝ) / (S : ℝ) := by
  have hS := S_posR
  have ha1 : |a| ≤ (A.absHi : ℝ) / (S : ℝ) := Iv.abs_le_absHi ha
  have hb1 : |b| ≤ (B.absHi : ℝ) / (S : ℝ) := Iv.abs_le_absHi hb
  have ha_sq : a ^ 2 ≤ ((A.absHi : ℝ) / (S : ℝ)) ^ 2 := by
    have : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    rw [this]; exact pow_le_pow_left₀ (abs_nonneg a) ha1 2
  have hb_sq : b ^ 2 ≤ ((B.absHi : ℝ) / (S : ℝ)) ^ 2 := by
    have : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
    rw [this]; exact pow_le_pow_left₀ (abs_nonneg b) hb1 2
  have hcs : (a * Real.cos θ + b * Real.sin θ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have h1 := sq_nonneg (a * Real.sin θ - b * Real.cos θ)
    have h2 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hRsqR : (A.absHi : ℝ) ^ 2 + (B.absHi : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have h1 : (A.absHi : ℝ) * (A.absHi : ℝ) + (B.absHi : ℝ) * (B.absHi : ℝ) ≤ (R : ℝ) * (R : ℝ) := by
      exact_mod_cast hRsq
    nlinarith
  have htot : (a * Real.cos θ + b * Real.sin θ) ^ 2 ≤ ((R : ℝ) / (S : ℝ)) ^ 2 := by
    have hdiv : ((A.absHi : ℝ) / (S : ℝ)) ^ 2 + ((B.absHi : ℝ) / (S : ℝ)) ^ 2 =
        ((A.absHi : ℝ) ^ 2 + (B.absHi : ℝ) ^ 2) / (S : ℝ) ^ 2 := by ring
    have h2 : ((A.absHi : ℝ) ^ 2 + (B.absHi : ℝ) ^ 2) / (S : ℝ) ^ 2 ≤
        ((R : ℝ) / (S : ℝ)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hRsqR (sq_nonneg _)
    linarith
  have hnn : 0 ≤ (R : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast hR0) (le_of_lt hS)
  exact abs_le_of_sq_le_sq htot hnn

private lemma nonneg_on_Icc_of_deriv {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0)
    (hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact hf' x (interior_subset hx)
  intro t ht
  exact h0.trans (hmono ⟨le_rfl, zero_le_one⟩ ht ht.1)

private lemma taylor2_1d {g g' g'' : ℝ → ℝ} {K : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, g'' t ≤ K) :
    g 1 ≤ g 0 + g' 0 + K / 2 := by
  let ψ : ℝ → ℝ := fun t => g 0 + g' 0 * t + (K / 2) * t ^ 2 - g t
  let ψ' : ℝ → ℝ := fun t => g' 0 + K * t - g' t
  let ψ'' : ℝ → ℝ := fun t => K - g'' t
  have hψ : ∀ t, HasDerivAt ψ (ψ' t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => g 0 + g' 0 * x) (0 + g' 0 * 1) t :=
      (hasDerivAt_const t (g 0)).add ((hasDerivAt_id' t).const_mul (g' 0))
    have h2 : HasDerivAt (fun x : ℝ => (K / 2) * x ^ 2) ((K / 2) * (2 * t ^ 1)) t :=
      ((hasDerivAt_pow 2 t).const_mul (K / 2))
    convert (h1.add h2).sub (hg t) using 1; dsimp [ψ']; ring
  have hψ' : ∀ t, HasDerivAt ψ' (ψ'' t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => g' 0 + K * x) (0 + K * 1) t :=
      (hasDerivAt_const t (g' 0)).add ((hasDerivAt_id' t).const_mul K)
    convert h1.sub (hg' t) using 1; dsimp [ψ'']; ring
  have hψ'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t :=
    nonneg_on_Icc_of_deriv hψ' (by dsimp [ψ']; ring_nf; exact le_rfl)
      (fun t ht => sub_nonneg.mpr (hK t ht))
  have hψ_1 : 0 ≤ ψ 1 :=
    nonneg_on_Icc_of_deriv hψ (by dsimp [ψ]; ring_nf; exact le_rfl) hψ'_nn 1 ⟨zero_le_one, le_rfl⟩
  dsimp [ψ] at hψ_1
  linarith

private lemma trig7_taylor2_bound
    {A0 A1 B1 A2 B2 A12 B12 a1 a2 φ₁ φ₂ d R1 R2 R12 : ℝ}
    (h1 : |φ₁ - a1| ≤ d) (h2 : |φ₂ - a2| ≤ d)
    (hR1 : ∀ θ, |A1 * Real.cos θ + B1 * Real.sin θ| ≤ R1)
    (hR2 : ∀ θ, |A2 * Real.cos θ + B2 * Real.sin θ| ≤ R2)
    (hR12 : ∀ θ, |A12 * Real.cos θ + B12 * Real.sin θ| ≤ R12) :
    let G0 := A0 + A1 * Real.cos a1 + B1 * Real.sin a1 +
              A2 * Real.cos a2 + B2 * Real.sin a2 +
              A12 * Real.cos (a1 - a2) + B12 * Real.sin (a1 - a2)
    let G1 := -A1 * Real.sin a1 + B1 * Real.cos a1 -
              A12 * Real.sin (a1 - a2) + B12 * Real.cos (a1 - a2)
    let G2 := -A2 * Real.sin a2 + B2 * Real.cos a2 +
              A12 * Real.sin (a1 - a2) - B12 * Real.cos (a1 - a2)
    A0 + A1 * Real.cos φ₁ + B1 * Real.sin φ₁ +
      A2 * Real.cos φ₂ + B2 * Real.sin φ₂ +
      A12 * Real.cos (φ₁ - φ₂) + B12 * Real.sin (φ₁ - φ₂) ≤
      G0 + (|G1| + |G2|) * d + (R1 + R2 + 4 * R12) * d ^ 2 / 2 := by
  intro G0 G1 G2
  set h1v : ℝ := φ₁ - a1
  set h2v : ℝ := φ₂ - a2
  let θ1 : ℝ → ℝ := fun t => a1 + t * h1v
  let θ2 : ℝ → ℝ := fun t => a2 + t * h2v
  let θ12 : ℝ → ℝ := fun t => (a1 - a2) + t * (h1v - h2v)
  let g : ℝ → ℝ := fun t =>
    A0 + A1 * Real.cos (θ1 t) + B1 * Real.sin (θ1 t) +
    A2 * Real.cos (θ2 t) + B2 * Real.sin (θ2 t) +
    A12 * Real.cos (θ12 t) + B12 * Real.sin (θ12 t)
  let g' : ℝ → ℝ := fun t =>
    h1v * (-A1 * Real.sin (θ1 t) + B1 * Real.cos (θ1 t)) +
    h2v * (-A2 * Real.sin (θ2 t) + B2 * Real.cos (θ2 t)) +
    (h1v - h2v) * (-A12 * Real.sin (θ12 t) + B12 * Real.cos (θ12 t))
  let g'' : ℝ → ℝ := fun t =>
    -(h1v ^ 2) * (A1 * Real.cos (θ1 t) + B1 * Real.sin (θ1 t)) -
    (h2v ^ 2) * (A2 * Real.cos (θ2 t) + B2 * Real.sin (θ2 t)) -
    (h1v - h2v) ^ 2 * (A12 * Real.cos (θ12 t) + B12 * Real.sin (θ12 t))
  have hd_lin : ∀ (α β t : ℝ), HasDerivAt (fun x : ℝ => α + x * β) β t := fun α β t => by
    convert (hasDerivAt_const t α).add ((hasDerivAt_id' t).mul_const β) using 1; ring
  have hd_cos : ∀ (α β c t : ℝ),
      HasDerivAt (fun x : ℝ => c * Real.cos (α + x * β)) (-c * β * Real.sin (α + t * β)) t := by
    intro α β c t
    convert ((hd_lin α β t).cos).const_mul c using 1; ring
  have hd_sin : ∀ (α β c t : ℝ),
      HasDerivAt (fun x : ℝ => c * Real.sin (α + x * β)) (c * β * Real.cos (α + t * β)) t := by
    intro α β c t
    convert ((hd_lin α β t).sin).const_mul c using 1; ring
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have h := ((((((hasDerivAt_const t A0).add (hd_cos a1 h1v A1 t)).add
      (hd_sin a1 h1v B1 t)).add (hd_cos a2 h2v A2 t)).add (hd_sin a2 h2v B2 t)).add
      (hd_cos (a1 - a2) (h1v - h2v) A12 t)).add (hd_sin (a1 - a2) (h1v - h2v) B12 t)
    convert h using 1; dsimp [g', θ1, θ2, θ12]; ring
  have hg' : ∀ t, HasDerivAt g' (g'' t) t := fun t => by
    have ha := ((hd_sin a1 h1v (-A1) t).add (hd_cos a1 h1v B1 t)).const_mul h1v
    have hb := ((hd_sin a2 h2v (-A2) t).add (hd_cos a2 h2v B2 t)).const_mul h2v
    have hc := ((hd_sin (a1 - a2) (h1v - h2v) (-A12) t).add
      (hd_cos (a1 - a2) (h1v - h2v) B12 t)).const_mul (h1v - h2v)
    convert (ha.add hb).add hc using 1; dsimp [g'', θ1, θ2, θ12]; ring
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, g'' t ≤ (R1 + R2 + 4 * R12) * d ^ 2 := by
    intro t _
    have hb1 := (abs_le.mp (hR1 (θ1 t))).1
    have hb2 := (abs_le.mp (hR2 (θ2 t))).1
    have hb12 := (abs_le.mp (hR12 (θ12 t))).1
    have hh1 : h1v ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs h1v]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hh2 : h2v ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs h2v]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hh12 : (h1v - h2v) ^ 2 ≤ 4 * d ^ 2 := by
      have htri : |h1v - h2v| ≤ 2 * d := by
        have := abs_sub h1v h2v; linarith
      have := pow_le_pow_left₀ (abs_nonneg (h1v - h2v)) htri 2
      rw [sq_abs] at this; linarith
    have hR1_nn : 0 ≤ R1 := (abs_nonneg _).trans (hR1 0)
    have hR2_nn : 0 ≤ R2 := (abs_nonneg _).trans (hR2 0)
    have hR12_nn : 0 ≤ R12 := (abs_nonneg _).trans (hR12 0)
    dsimp [g'']
    nlinarith [sq_nonneg h1v, sq_nonneg h2v, sq_nonneg (h1v - h2v)]
  have hT2 := taylor2_1d hg hg' hK
  have hg1 : g 1 = A0 + A1 * Real.cos φ₁ + B1 * Real.sin φ₁ +
      A2 * Real.cos φ₂ + B2 * Real.sin φ₂ +
      A12 * Real.cos (φ₁ - φ₂) + B12 * Real.sin (φ₁ - φ₂) := by
    dsimp [g, θ1, θ2, θ12, h1v, h2v]
    have e1 : a1 + 1 * (φ₁ - a1) = φ₁ := by ring
    have e2 : a2 + 1 * (φ₂ - a2) = φ₂ := by ring
    have e3 : a1 - a2 + 1 * (φ₁ - a1 - (φ₂ - a2)) = φ₁ - φ₂ := by ring
    rw [e1, e2, e3]
  have hg0 : g 0 = G0 := by
    dsimp [g, G0, θ1, θ2, θ12]; simp
  have hgp0 : g' 0 = h1v * G1 + h2v * G2 := by
    dsimp [g', G1, G2, θ1, θ2, θ12]; simp; ring
  have hgrad : g' 0 ≤ (|G1| + |G2|) * d := by
    rw [hgp0]
    have c1 : h1v * G1 ≤ |G1| * d := by
      calc
        h1v * G1 ≤ |h1v * G1| := le_abs_self _
        _ = |h1v| * |G1| := abs_mul h1v G1
        _ ≤ d * |G1| := mul_le_mul_of_nonneg_right h1 (abs_nonneg G1)
        _ = |G1| * d := mul_comm _ _
    have c2 : h2v * G2 ≤ |G2| * d := by
      calc
        h2v * G2 ≤ |h2v * G2| := le_abs_self _
        _ = |h2v| * |G2| := abs_mul h2v G2
        _ ≤ d * |G2| := mul_le_mul_of_nonneg_right h2 (abs_nonneg G2)
        _ = |G2| * d := mul_comm _ _
    linarith
  rw [← hg1]
  linarith

/-! ### 4. Pure-Kernel Cell Checker & Dyadic Partition Cover Soundness -/

/-- A single dyadic cell certificate on $[k_1\pi/2^s, (k_1+1)\pi/2^s] \times [k_2\pi/2^s, (k_2+1)\pi/2^s]$. -/
structure SpecCell where
  s : ℕ
  k1 : ℕ
  k2 : ℕ
  R1 : ℤ
  R2 : ℤ
  R12 : ℤ
  rTree : BT ℤ
  deriving DecidableEq

def SpecCell.covers (sMax i1 i2 : ℕ) (c : SpecCell) : Bool :=
  decide (c.s ≤ sMax ∧ i1 / (2 ^ (sMax - c.s)) = c.k1 ∧ i2 / (2 ^ (sMax - c.s)) = c.k2)

def checkCover (sMax : ℕ) (cells : BT SpecCell) : Bool :=
  allPow2 sMax 0 fun i1 =>
    allPow2 (sMax + 1) 0 fun i2 =>
      cells.any (fun c => c.covers sMax i1 i2)

def checkCell (M : ℕ) (uN uD tN tD : ℤ) (intTree : BT CellIv7) (c : SpecCell) : Bool :=
  if c.s ≤ 4 then
    match zipAccum M intTree c.rTree with
    | none => false
    | some acc =>
      let mul64 : ℕ := 32 / 2 ^ c.s
      let n1 : ℤ := ((2 * c.k1 + 1) * mul64 : ℕ)
      let n2 : ℤ := ((2 * c.k2 + 1) * mul64 : ℕ)
      let (s1, c1) := sinCosPi64 n1
      let (s2, c2) := sinCosPi64 n2
      let (s12, c12) := sinCosPi64 (n1 - n2)
      let B0 := (((((acc.c0.add (acc.c1.mul c1)).add (acc.s1.mul s1)).add
          (acc.c2.mul c2)).add (acc.s2.mul s2)).add (acc.c12.mul c12)).add (acc.s12.mul s12)
      let g1 := ((acc.c1.mul s1).neg.add (acc.s1.mul c1)).add
          ((acc.c12.mul s12).neg.add (acc.s12.mul c12))
      let g2 := ((acc.c2.mul s2).neg.add (acc.s2.mul c2)).add
          ((acc.c12.mul s12).add (acc.s12.mul c12).neg)
      let dHi := cdiv PI_HI (2 * (2 ^ c.s : ℤ))
      let t1 := cdiv ((g1.absHi + g2.absHi) * dHi) S
      let t2 := cdiv ((c.R1 + c.R2 + 4 * c.R12) * dHi * dHi) (2 * S * S)
      let BHi := B0.hi + t1 + t2
      let v := 50 * uD * BHi - 2 * 31 * uN * S
      let denom := 31 * uD * S
      decide (0 ≤ c.R1 ∧ 0 ≤ c.R2 ∧ 0 ≤ c.R12 ∧
        acc.c1.absHi * acc.c1.absHi + acc.s1.absHi * acc.s1.absHi ≤ c.R1 * c.R1 ∧
        acc.c2.absHi * acc.c2.absHi + acc.s2.absHi * acc.s2.absHi ≤ c.R2 * c.R2 ∧
        acc.c12.absHi * acc.c12.absHi + acc.s12.absHi * acc.s12.absHi ≤ c.R12 * c.R12 ∧
        (v ≤ 0 ∨ v * v * tD ≤ 4 * tN * denom * denom))
  else false

private lemma checkCell_sound {p q M dM : ℕ} {uN uD wN wD tN tD : ℤ} {c : SpecCell}
    (huN : 0 < uN) (huD : 0 < uD) (hwN : 0 < wN) (hwD : 0 < wD)
    (htN : 0 ≤ tN) (htD : 0 < tD)
    (hM_eq : M = 2 ^ dM) (hM_pos : 0 < M) (hM_div : M ∣ 128)
    (hchk : checkCell M uN uD tN tD (buildIntTree p q uN uD wN wD M dM 0) c = true)
    {φ₁ φ₂ : ℝ}
    (hφ1 : |φ₁ - ((2 * c.k1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ c.s : ℝ))| ≤
      Real.pi / (2 * (2 ^ c.s : ℝ)))
    (hφ2 : |φ₂ - ((2 * c.k2 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ c.s : ℝ))| ≤
      Real.pi / (2 * (2 ^ c.s : ℝ))) :
    let u : ℝ := (uN : ℝ) / (uD : ℝ)
    let w : ℝ := (wN : ℝ) / (wD : ℝ)
    let target : ℝ := (tN : ℝ) / (tD : ℝ)
    L1_Tparam u w p q φ₁ φ₂ ≤ (2 * u + 2 * Real.sqrt target) / Erdos513.gamma0 := by
  intro u w target
  unfold checkCell at hchk
  split_ifs at hchk with hs4
  cases hzip : zipAccum M (buildIntTree p q uN uD wN wD M dM 0) c.rTree with
  | none => rw [hzip] at hchk; cases hchk
  | some acc =>
    rw [hzip] at hchk
    dsimp only at hchk
    rw [decide_eq_true_eq] at hchk
    rcases hchk with ⟨hR1_0, hR2_0, hR12_0, hR1_sq, hR2_sq, hR12_sq, hchk⟩
    obtain ⟨A0, A1, B1, A2, B2, A12, B12, hmem, hL1⟩ :=
      zipAccum_spec huN huD hwN hwD hM_pos hM_div dM 0 c.rTree acc hzip
    have hL1_full : L1_Tparam u w p q φ₁ φ₂ ≤
        A0 + A1 * Real.cos φ₁ + B1 * Real.sin φ₁ +
        A2 * Real.cos φ₂ + B2 * Real.sin φ₂ +
        A12 * Real.cos (φ₁ - φ₂) + B12 * Real.sin (φ₁ - φ₂) := by
      have h := hL1 φ₁ φ₂
      have h0 : 2 * Real.pi * ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
      have h2pi : 2 * Real.pi * ((0 + 2 ^ dM : ℕ) : ℝ) / (M : ℝ) = 2 * Real.pi := by
        rw [zero_add, ← hM_eq]
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h0, h2pi] at h
      exact h
    let mul64 : ℕ := 32 / 2 ^ c.s
    have hmul_eq : (mul64 : ℝ) * (2 ^ c.s : ℝ) = 32 := by
      have hnat : mul64 * 2 ^ c.s = 32 := by
        dsimp [mul64]
        interval_cases c.s <;> decide
      exact_mod_cast hnat
    let n1 : ℤ := ((2 * c.k1 + 1) * mul64 : ℕ)
    let n2 : ℤ := ((2 * c.k2 + 1) * mul64 : ℕ)
    let a1 : ℝ := ((2 * c.k1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ c.s : ℝ))
    let a2 : ℝ := ((2 * c.k2 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ c.s : ℝ))
    let dRad : ℝ := Real.pi / (2 * (2 ^ c.s : ℝ))
    have ha1_eq : (n1 : ℝ) * Real.pi / 64 = a1 := by
      dsimp [n1, a1]; push_cast
      have hpow_ne : (2 ^ c.s : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    have ha2_eq : (n2 : ℝ) * Real.pi / 64 = a2 := by
      dsimp [n2, a2]; push_cast
      have hpow_ne : (2 ^ c.s : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    have ha12_eq : ((n1 - n2 : ℤ) : ℝ) * Real.pi / 64 = a1 - a2 := by
      push_cast; rw [sub_mul, sub_div, ha1_eq, ha2_eq]
    have hsc1 := sinCosPi64_mem n1; rw [ha1_eq] at hsc1
    have hsc2 := sinCosPi64_mem n2; rw [ha2_eq] at hsc2
    have hsc12 := sinCosPi64_mem (n1 - n2); rw [ha12_eq] at hsc12
    set s1 := (sinCosPi64 n1).1; set c1 := (sinCosPi64 n1).2
    set s2 := (sinCosPi64 n2).1; set c2 := (sinCosPi64 n2).2
    set s12 := (sinCosPi64 (n1 - n2)).1; set c12 := (sinCosPi64 (n1 - n2)).2
    set B0 := (((((acc.c0.add (acc.c1.mul c1)).add (acc.s1.mul s1)).add
        (acc.c2.mul c2)).add (acc.s2.mul s2)).add (acc.c12.mul c12)).add (acc.s12.mul s12)
    set g1 := ((acc.c1.mul s1).neg.add (acc.s1.mul c1)).add
        ((acc.c12.mul s12).neg.add (acc.s12.mul c12))
    set g2 := ((acc.c2.mul s2).neg.add (acc.s2.mul c2)).add
        ((acc.c12.mul s12).add (acc.s12.mul c12).neg)
    set R1 := c.R1
    set R2 := c.R2
    set R12 := c.R12
    set dHi := cdiv PI_HI (2 * (2 ^ c.s : ℤ))
    set t1 := cdiv ((g1.absHi + g2.absHi) * dHi) S
    set t2 := cdiv ((R1 + R2 + 4 * R12) * dHi * dHi) (2 * S * S)
    set BHi := B0.hi + t1 + t2
    have hB0_mem : B0.mem (A0 + A1 * Real.cos a1 + B1 * Real.sin a1 +
        A2 * Real.cos a2 + B2 * Real.sin a2 +
        A12 * Real.cos (a1 - a2) + B12 * Real.sin (a1 - a2)) :=
      Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add hmem.1
        (Iv.mem_mul hmem.2.1 hsc1.2)) (Iv.mem_mul hmem.2.2.1 hsc1.1))
        (Iv.mem_mul hmem.2.2.2.1 hsc2.2)) (Iv.mem_mul hmem.2.2.2.2.1 hsc2.1))
        (Iv.mem_mul hmem.2.2.2.2.2.1 hsc12.2)) (Iv.mem_mul hmem.2.2.2.2.2.2 hsc12.1)
    have hg1_mem : g1.mem (-A1 * Real.sin a1 + B1 * Real.cos a1 -
        A12 * Real.sin (a1 - a2) + B12 * Real.cos (a1 - a2)) := by
      have h := Iv.mem_add
        (Iv.mem_add (Iv.mem_neg (Iv.mem_mul hmem.2.1 hsc1.1)) (Iv.mem_mul hmem.2.2.1 hsc1.2))
        (Iv.mem_add (Iv.mem_neg (Iv.mem_mul hmem.2.2.2.2.2.1 hsc12.1))
          (Iv.mem_mul hmem.2.2.2.2.2.2 hsc12.2))
      convert h using 1; ring
    have hg2_mem : g2.mem (-A2 * Real.sin a2 + B2 * Real.cos a2 +
        A12 * Real.sin (a1 - a2) - B12 * Real.cos (a1 - a2)) := by
      have h := Iv.mem_add
        (Iv.mem_add (Iv.mem_neg (Iv.mem_mul hmem.2.2.2.1 hsc2.1))
          (Iv.mem_mul hmem.2.2.2.2.1 hsc2.2))
        (Iv.mem_add (Iv.mem_mul hmem.2.2.2.2.2.1 hsc12.1)
          (Iv.mem_neg (Iv.mem_mul hmem.2.2.2.2.2.2 hsc12.2)))
      convert h using 1; ring
    have hd_pos : 0 ≤ dRad := by dsimp [dRad]; positivity
    have hS := S_posR
    have hdHi_ge : dRad ≤ (dHi : ℝ) / (S : ℝ) := by
      have hpi_hi := pi_bounds.2
      have hden_pos : (0 : ℤ) < 2 * (2 ^ c.s : ℤ) := by positivity
      have hc := divR_le_cdiv (a := PI_HI) hden_pos
      have h1 : dRad ≤ ((PI_HI : ℝ) / (S : ℝ)) / (2 * (2 ^ c.s : ℝ)) :=
        div_le_div_of_nonneg_right hpi_hi (by positivity)
      have h2 : ((PI_HI : ℝ) / (S : ℝ)) / (2 * (2 ^ c.s : ℝ)) =
          ((PI_HI : ℝ) / ((2 * (2 ^ c.s : ℤ) : ℤ) : ℝ)) / (S : ℝ) := by
        push_cast; ring
      exact h1.trans_eq h2 |>.trans (div_le_div_of_nonneg_right hc (le_of_lt hS))
    have ht1_ge : ((|(-A1 * Real.sin a1 + B1 * Real.cos a1 -
          A12 * Real.sin (a1 - a2) + B12 * Real.cos (a1 - a2))| +
        |(-A2 * Real.sin a2 + B2 * Real.cos a2 +
          A12 * Real.sin (a1 - a2) - B12 * Real.cos (a1 - a2))|) * dRad) ≤ (t1 : ℝ) / (S : ℝ) := by
      have ha1 := Iv.abs_le_absHi hg1_mem
      have ha2 := Iv.abs_le_absHi hg2_mem
      have hsum : |(-A1 * Real.sin a1 + B1 * Real.cos a1 -
            A12 * Real.sin (a1 - a2) + B12 * Real.cos (a1 - a2))| +
          |(-A2 * Real.sin a2 + B2 * Real.cos a2 +
            A12 * Real.sin (a1 - a2) - B12 * Real.cos (a1 - a2))| ≤
          ((g1.absHi + g2.absHi : ℤ) : ℝ) / (S : ℝ) := by
        push_cast; rw [add_div]; linarith
      have hmul := mul_le_mul hsum hdHi_ge hd_pos
        (div_nonneg (by exact_mod_cast add_nonneg (Iv.absHi_nonneg g1) (Iv.absHi_nonneg g2)) (le_of_lt hS))
      have hc := divR_le_cdiv (a := (g1.absHi + g2.absHi) * dHi) S_pos
      have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hS)
      have heq : (((g1.absHi + g2.absHi : ℤ) : ℝ) / (S : ℝ)) * ((dHi : ℝ) / (S : ℝ)) =
          (((g1.absHi + g2.absHi) * dHi : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) := by push_cast; ring
      exact hmul.trans_eq heq |>.trans hdiv
    have ht2_ge : (((R1 : ℝ) / (S : ℝ) + (R2 : ℝ) / (S : ℝ) + 4 * ((R12 : ℝ) / (S : ℝ))) * dRad ^ 2 / 2) ≤
        (t2 : ℝ) / (S : ℝ) := by
      have hR_nn : (0 : ℤ) ≤ R1 + R2 + 4 * R12 := by linarith
      have hsq_d : dRad ^ 2 ≤ ((dHi : ℝ) / (S : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hd_pos hdHi_ge 2
      have h1 : (((R1 : ℝ) / (S : ℝ) + (R2 : ℝ) / (S : ℝ) + 4 * ((R12 : ℝ) / (S : ℝ))) * dRad ^ 2 / 2) ≤
          (((R1 + R2 + 4 * R12 : ℤ) : ℝ) / (S : ℝ)) * ((dHi : ℝ) / (S : ℝ)) ^ 2 / 2 := by
        have heq1 : (R1 : ℝ) / (S : ℝ) + (R2 : ℝ) / (S : ℝ) + 4 * ((R12 : ℝ) / (S : ℝ)) =
            ((R1 + R2 + 4 * R12 : ℤ) : ℝ) / (S : ℝ) := by push_cast; ring
        rw [heq1]
        have hnn : 0 ≤ ((R1 + R2 + 4 * R12 : ℤ) : ℝ) / (S : ℝ) :=
          div_nonneg (by exact_mod_cast hR_nn) (le_of_lt hS)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_d hnn) (by norm_num)
      have hc := divR_le_cdiv (a := (R1 + R2 + 4 * R12) * dHi * dHi) (b := 2 * S * S) (by
        have := S_pos; positivity)
      have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hS)
      have heq2 : (((R1 + R2 + 4 * R12 : ℤ) : ℝ) / (S : ℝ)) * ((dHi : ℝ) / (S : ℝ)) ^ 2 / 2 =
          (((R1 + R2 + 4 * R12) * dHi * dHi : ℤ) : ℝ) / ((2 * S * S : ℤ) : ℝ) / (S : ℝ) := by
        push_cast; ring
      exact h1.trans_eq heq2 |>.trans hdiv
    have hT2 := trig7_taylor2_bound (A0 := A0) hφ1 hφ2
      (hypot_spec hmem.2.1 hmem.2.2.1 hR1_0 hR1_sq)
      (hypot_spec hmem.2.2.2.1 hmem.2.2.2.2.1 hR2_0 hR2_sq)
      (hypot_spec hmem.2.2.2.2.2.1 hmem.2.2.2.2.2.2 hR12_0 hR12_sq)
    have hL1_BHi : L1_Tparam u w p q φ₁ φ₂ ≤ (BHi : ℝ) / (S : ℝ) := by
      have hB0_hi := hB0_mem.2
      have hsum : (B0.hi : ℝ) / (S : ℝ) + (t1 : ℝ) / (S : ℝ) + (t2 : ℝ) / (S : ℝ) =
          (BHi : ℝ) / (S : ℝ) := by dsimp [BHi]; push_cast; ring
      linarith
    have hγ_pos : (0 : ℝ) < Erdos513.gamma0 := by unfold Erdos513.gamma0; norm_num
    have hBHi_le : (BHi : ℝ) / (S : ℝ) ≤ (2 * u + 2 * Real.sqrt target) / Erdos513.gamma0 := by
      rw [le_div_iff₀ hγ_pos]
      have htarget_nn : 0 ≤ target :=
        div_nonneg (by exact_mod_cast htN) (le_of_lt (by exact_mod_cast htD))
      have hsq_rt : (2 * Real.sqrt target) ^ 2 = 4 * target := by
        rw [mul_pow, Real.sq_sqrt htarget_nn]; ring
      have hrt_nn : 0 ≤ 2 * Real.sqrt target := by positivity
      have huD_pos : (0 : ℝ) < (uD : ℝ) := by exact_mod_cast huD
      have htD_pos : (0 : ℝ) < (tD : ℝ) := by exact_mod_cast htD
      have hden_pos : (0 : ℝ) < 31 * (uD : ℝ) * (S : ℝ) := by positivity
      set v : ℤ := 50 * uD * BHi - 2 * 31 * uN * S
      have hv_eq : (BHi : ℝ) / (S : ℝ) * Erdos513.gamma0 - 2 * u =
          (v : ℝ) / (31 * (uD : ℝ) * (S : ℝ)) := by
        unfold Erdos513.gamma0; dsimp [u, v]; push_cast; field_simp; ring
      rcases hchk with hv_le | hv_sq
      · have h1 : (v : ℝ) / (31 * (uD : ℝ) * (S : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hv_le) (le_of_lt hden_pos)
        linarith
      · have hsqR : ((v : ℝ) * (v : ℝ)) * (tD : ℝ) ≤
            4 * (tN : ℝ) * (31 * (uD : ℝ) * (S : ℝ)) * (31 * (uD : ℝ) * (S : ℝ)) := by
          exact_mod_cast hv_sq
        have hsq_div : ((v : ℝ) / (31 * (uD : ℝ) * (S : ℝ))) ^ 2 ≤ (2 * Real.sqrt target) ^ 2 := by
          rw [hsq_rt]
          dsimp [target]
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hden_pos)]
          have : 4 * ((tN : ℝ) / (tD : ℝ)) * (31 * (uD : ℝ) * (S : ℝ)) ^ 2 =
              (4 * (tN : ℝ) * (31 * (uD : ℝ) * (S : ℝ)) * (31 * (uD : ℝ) * (S : ℝ))) / (tD : ℝ) := by
            field_simp
          rw [this, le_div_iff₀ htD_pos]
          linarith
        have hle_rt : (v : ℝ) / (31 * (uD : ℝ) * (S : ℝ)) ≤ 2 * Real.sqrt target := by
          nlinarith
        linarith
    exact hL1_BHi.trans hBHi_le

private lemma floor_grid_idx {x : ℝ} {N : ℕ} (hN : 0 < N) (hx0 : 0 ≤ x) (hxN : x ≤ (N : ℝ)) :
    ∃ i : ℕ, i < N ∧ (i : ℝ) ≤ x ∧ x ≤ ((i + 1 : ℕ) : ℝ) := by
  by_cases hlt : x < (N : ℝ)
  · let i : ℕ := Int.toNat ⌊x⌋
    have hfl0 : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
    have hiZ : (i : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg hfl0
    have hiR : (i : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast hiZ
    have hle : (i : ℝ) ≤ x := by rw [hiR]; exact Int.floor_le x
    have hlt1 : x < ((i + 1 : ℕ) : ℝ) := by push_cast; rw [hiR]; exact Int.lt_floor_add_one x
    have hi_lt : i < N := by
      have : (i : ℝ) < (N : ℝ) := hle.trans_lt hlt
      exact_mod_cast this
    exact ⟨i, hi_lt, hle, le_of_lt hlt1⟩
  · refine ⟨N - 1, by omega, ?_, ?_⟩
    · have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [this]; linarith
    · have : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
        have : N - 1 + 1 = N := by omega
        rw [this]
      rw [this]; exact hxN

/-- Generic certificate soundness: if `intTree` matches `buildIntTree`, all cells pass `checkCell`,
and `checkCover` passes on $[0, \pi] \times [0, 2\pi]$, then $\|c(-p) c(p)\| \le t_N / t_D$. -/
theorem pair_bound_of_cert {c : ℤ → ℂ} {p q M dM sMax : ℕ} {uN uD wN wD tN tD : ℤ}
    {intTree : BT CellIv7} {cells : BT SpecCell}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (huN : 0 < uN) (huD : 0 < uD) (hwN : 0 < wN) (hwD : 0 < wD)
    (htN : 0 ≤ tN) (htD : 0 < tD)
    (hM_eq : M = 2 ^ dM) (hM_pos : 0 < M) (hM_div : M ∣ 128)
    (hint : intTree = buildIntTree p q uN uD wN wD M dM 0)
    (hcells : cells.all (checkCell M uN uD tN tD intTree) = true)
    (hcover : checkCover sMax cells = true)
    (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c (q : ℤ) = 1) :
    ‖c (-(p : ℤ)) * c (p : ℤ)‖ ≤ (tN : ℝ) / (tD : ℝ) := by
  let u : ℝ := (uN : ℝ) / (uD : ℝ)
  let w : ℝ := (wN : ℝ) / (wD : ℝ)
  let target : ℝ := (tN : ℝ) / (tD : ℝ)
  have hw_pos : 0 < w := div_pos (by exact_mod_cast hwN) (by exact_mod_cast hwD)
  have ht_nn : 0 ≤ target := div_nonneg (by exact_mod_cast htN) (le_of_lt (by exact_mod_cast htD))
  have hγ_ne : Erdos513.gamma0 ≠ 0 := by unfold Erdos513.gamma0; norm_num
  refine prod_bound_of_L1_bound hp hq hpq (u := u) hw_pos ht_nn hdual hc0 hcq
    (B := (2 * u + 2 * Real.sqrt target) / Erdos513.gamma0) ?_ ?_
  · refine L1_Tparam_le_of_fund_domain fun φ₁ hφ₁ φ₂ hφ₂ => ?_
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    let N : ℕ := 2 ^ sMax
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have h2N_pos : 0 < 2 ^ (sMax + 1) := by positivity
    have hx1_0 : 0 ≤ (φ₁ / Real.pi) * (N : ℝ) := by
      have := hφ₁.1; positivity
    have hx1_N : (φ₁ / Real.pi) * (N : ℝ) ≤ (N : ℝ) := by
      have : φ₁ / Real.pi ≤ 1 := (div_le_one hpi_pos).mpr hφ₁.2
      nlinarith
    have hx2_0 : 0 ≤ (φ₂ / Real.pi) * (N : ℝ) := by
      have := hφ₂.1; positivity
    have hx2_2N : (φ₂ / Real.pi) * (N : ℝ) ≤ ((2 ^ (sMax + 1) : ℕ) : ℝ) := by
      have : φ₂ / Real.pi ≤ 2 := (div_le_iff₀ hpi_pos).mpr (by linarith [hφ₂.2])
      have hpow : ((2 ^ (sMax + 1) : ℕ) : ℝ) = 2 * (N : ℝ) := by dsimp [N]; push_cast; ring
      rw [hpow]; nlinarith
    obtain ⟨i1, hi1_lt, hi1_lo, hi1_hi⟩ := floor_grid_idx hN_pos hx1_0 hx1_N
    obtain ⟨i2, hi2_lt, hi2_lo, hi2_hi⟩ := floor_grid_idx h2N_pos hx2_0 hx2_2N
    unfold checkCover at hcover
    have hc1 := (allPow2_iff sMax 0 _).mp hcover i1 (Nat.zero_le _) (by simpa [N] using hi1_lt)
    have hc2 := (allPow2_iff (sMax + 1) 0 _).mp hc1 i2 (Nat.zero_le _) (by simpa using hi2_lt)
    obtain ⟨cell, hcell_mem, hcell_cov⟩ := BT.any_iff.mp hc2
    unfold SpecCell.covers at hcell_cov
    rw [decide_eq_true_eq] at hcell_cov
    rcases hcell_cov with ⟨hs_le, hdiv1, hdiv2⟩
    have hcell_ok : checkCell M uN uD tN tD (buildIntTree p q uN uD wN wD M dM 0) cell = true := by
      rw [← hint]; exact BT.all_iff.mp hcells cell hcell_mem
    let mult : ℕ := 2 ^ (sMax - cell.s)
    have hN_mul : N = 2 ^ cell.s * mult := by
      dsimp [N, mult]
      rw [← pow_add, Nat.add_sub_of_le hs_le]
    have hmult_pos : 0 < mult := by dsimp [mult]; positivity
    have hbd1 : |φ₁ - ((2 * cell.k1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ cell.s : ℝ))| ≤
        Real.pi / (2 * (2 ^ cell.s : ℝ)) := by
      have hk1_lo : cell.k1 * mult ≤ i1 := by
        have := Nat.div_mul_le_self i1 mult; rw [hdiv1] at this; exact this
      have hk1_hi : i1 + 1 ≤ (cell.k1 + 1) * mult := by
        have := Nat.lt_mul_div_succ i1 hmult_pos; rw [hdiv1] at this; nlinarith
      have hloR : ((cell.k1 * mult : ℕ) : ℝ) ≤ (φ₁ / Real.pi) * (N : ℝ) :=
        (by exact_mod_cast hk1_lo : ((cell.k1 * mult : ℕ) : ℝ) ≤ (i1 : ℝ)).trans hi1_lo
      have hhiR : (φ₁ / Real.pi) * (N : ℝ) ≤ (((cell.k1 + 1) * mult : ℕ) : ℝ) :=
        hi1_hi.trans (by exact_mod_cast hk1_hi)
      rw [hN_mul] at hloR hhiR
      push_cast at hloR hhiR
      have hmulR : (0 : ℝ) < (mult : ℝ) := by exact_mod_cast hmult_pos
      have hpowR : (0 : ℝ) < (2 ^ cell.s : ℝ) := by positivity
      have h1 : (cell.k1 : ℝ) * Real.pi / (2 ^ cell.s : ℝ) ≤ φ₁ := by
        rw [div_le_iff₀ hpowR]
        have : (cell.k1 : ℝ) ≤ (φ₁ / Real.pi) * (2 ^ cell.s : ℝ) := by nlinarith
        have := mul_le_mul_of_nonneg_right this (le_of_lt hpi_pos)
        have heq : (φ₁ / Real.pi) * (2 ^ cell.s : ℝ) * Real.pi = φ₁ * (2 ^ cell.s : ℝ) := by
          field_simp
        linarith
      have h2 : φ₁ ≤ ((cell.k1 : ℝ) + 1) * Real.pi / (2 ^ cell.s : ℝ) := by
        rw [le_div_iff₀ hpowR]
        have : (φ₁ / Real.pi) * (2 ^ cell.s : ℝ) ≤ (cell.k1 : ℝ) + 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right this (le_of_lt hpi_pos)
        have heq : (φ₁ / Real.pi) * (2 ^ cell.s : ℝ) * Real.pi = φ₁ * (2 ^ cell.s : ℝ) := by
          field_simp
        linarith
      rw [abs_le]
      have ha : ((2 * cell.k1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ cell.s : ℝ)) -
          Real.pi / (2 * (2 ^ cell.s : ℝ)) = (cell.k1 : ℝ) * Real.pi / (2 ^ cell.s : ℝ) := by
        push_cast; field_simp; ring
      have hb : ((2 * cell.k1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ cell.s : ℝ)) +
          Real.pi / (2 * (2 ^ cell.s : ℝ)) = ((cell.k1 : ℝ) + 1) * Real.pi / (2 ^ cell.s : ℝ) := by
        push_cast; field_simp; ring
      constructor <;> linarith
    have hbd2 : |φ₂ - ((2 * cell.k2 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ cell.s : ℝ))| ≤
        Real.pi / (2 * (2 ^ cell.s : ℝ)) := by
      have hk2_lo : cell.k2 * mult ≤ i2 := by
        have := Nat.div_mul_le_self i2 mult; rw [hdiv2] at this; exact this
      have hk2_hi : i2 + 1 ≤ (cell.k2 + 1) * mult := by
        have := Nat.lt_mul_div_succ i2 hmult_pos; rw [hdiv2] at this; nlinarith
      have hloR : ((cell.k2 * mult : ℕ) : ℝ) ≤ (φ₂ / Real.pi) * (N : ℝ) :=
        (by exact_mod_cast hk2_lo : ((cell.k2 * mult : ℕ) : ℝ) ≤ (i2 : ℝ)).trans hi2_lo
      have hhiR : (φ₂ / Real.pi) * (N : ℝ) ≤ (((cell.k2 + 1) * mult : ℕ) : ℝ) :=
        hi2_hi.trans (by exact_mod_cast hk2_hi)
      rw [hN_mul] at hloR hhiR
      push_cast at hloR hhiR
      have hmulR : (0 : ℝ) < (mult : ℝ) := by exact_mod_cast hmult_pos
      have hpowR : (0 : ℝ) < (2 ^ cell.s : ℝ) := by positivity
      have h1 : (cell.k2 : ℝ) * Real.pi / (2 ^ cell.s : ℝ) ≤ φ₂ := by
        rw [div_le_iff₀ hpowR]
        have : (cell.k2 : ℝ) ≤ (φ₂ / Real.pi) * (2 ^ cell.s : ℝ) := by nlinarith
        have := mul_le_mul_of_nonneg_right this (le_of_lt hpi_pos)
        have heq : (φ₂ / Real.pi) * (2 ^ cell.s : ℝ) * Real.pi = φ₂ * (2 ^ cell.s : ℝ) := by
          field_simp
        linarith
      have h2 : φ₂ ≤ ((cell.k2 : ℝ) + 1) * Real.pi / (2 ^ cell.s : ℝ) := by
        rw [le_div_iff₀ hpowR]
        have : (φ₂ / Real.pi) * (2 ^ cell.s : ℝ) ≤ (cell.k2 : ℝ) + 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right this (le_of_lt hpi_pos)
        have heq : (φ₂ / Real.pi) * (2 ^ cell.s : ℝ) * Real.pi = φ₂ * (2 ^ cell.s : ℝ) := by
          field_simp
        linarith
      rw [abs_le]
      have ha : ((2 * cell.k2 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ cell.s : ℝ)) -
          Real.pi / (2 * (2 ^ cell.s : ℝ)) = (cell.k2 : ℝ) * Real.pi / (2 ^ cell.s : ℝ) := by
        push_cast; field_simp; ring
      have hb : ((2 * cell.k2 + 1 : ℕ) : ℝ) * Real.pi / (2 * (2 ^ cell.s : ℝ)) +
          Real.pi / (2 * (2 ^ cell.s : ℝ)) = ((cell.k2 : ℝ) + 1) * Real.pi / (2 ^ cell.s : ℝ) := by
        push_cast; field_simp; ring
      constructor <;> linarith
    exact checkCell_sound huN huD hwN hwD htN htD hM_eq hM_pos hM_div hcell_ok hbd1 hbd2
  · right
    have heq : Erdos513.gamma0 * ((2 * u + 2 * Real.sqrt target) / Erdos513.gamma0) - 2 * u =
        2 * Real.sqrt target := by field_simp; ring
    rw [heq, mul_pow, Real.sq_sqrt ht_nn]
    dsimp [target]; linarith

/-! ### 5. Certified Data & Pure-Kernel Verifications for All 5 Special Pairs -/

def intTree_12 : BT CellIv7 :=
  BT.node
  (BT.of8T
    (BT.of4
      (⟨⟨54676567376, 54676567427⟩, ⟨17148941436, 17148941469⟩, ⟨-1687655774, -1687655741⟩, ⟨13050651673, 13050651698⟩, ⟨-13, 13⟩, ⟨2133711514, 2133711518⟩, ⟨-210152244, -210152240⟩⟩)
      (⟨⟨53672099986, 53672100061⟩, ⟨16332164664, 16332164713⟩, ⟨-4950055100, -4950055059⟩, ⟨12924966746, 12924966795⟩, ⟨-19, 19⟩, ⟨2051714176, 2051714182⟩, ⟨-622380694, -622380690⟩⟩)
      (⟨⟨51701766351, 51701766402⟩, ⟨14762594493, 14762594534⟩, ⟨-7883129449, -7883129408⟩, ⟨12674807344, 12674807381⟩, ⟨-19, 19⟩, ⟨1890870614, 1890870618⟩, ⟨-1010691404, -1010691398⟩⟩)
      (⟨⟨48841285266, 48841285341⟩, ⟨12562748630, 12562748671⟩, ⟨-10297893415, -10297893366⟩, ⟨12302582624, 12302582661⟩, ⟨-25, 25⟩, ⟨1657361954, 1657361960⟩, ⟨-1360161810, -1360161804⟩⟩))
    (BT.of4
      (⟨⟨45200583429, 45200583479⟩, ⟨9903249852, 9903249893⟩, ⟨-12048451672, -12048451631⟩, ⟨11811877292, 11811877329⟩, ⟨-19, 19⟩, ⟨1360161804, 1360161808⟩, ⟨-1657361960, -1657361954⟩⟩)
      (⟨⟨40919570955, 40919571030⟩, ⟨6988313425, 6988313458⟩, ⟨-13043965669, -13043965620⟩, ⟨11207417126, 11207417164⟩, ⟨-25, 25⟩, ⟨1010691398, 1010691404⟩, ⟨-1890870618, -1890870614⟩⟩)
      (⟨⟨36162764782, 36162764833⟩, ⟨4038399200, 4038399250⟩, ⟨-13255899548, -13255899507⟩, ⟨10495023413, 10495023463⟩, ⟨-19, 19⟩, ⟨622380690, 622380694⟩, ⟨-2051714182, -2051714176⟩⟩)
      (⟨⟨31112966270, 31112966320⟩, ⟨1271520209, 1271520258⟩, ⟨-12719926829, -12719926780⟩, ⟨9681556877, 9681556933⟩, ⟨-31, 19⟩, ⟨210152240, 210152244⟩, ⟨-2133711518, -2133711514⟩⟩))
    (BT.of4
      (⟨⟨25964236341, 25964236391⟩, ⟨-1115185458, -1115185409⟩, ⟨-11532338802, -11532338745⟩, ⟨8774851673, 8774851723⟩, ⟨-25, 31⟩, ⟨-210152244, -210152240⟩, ⟨-2133711518, -2133711514⟩⟩)
      (⟨⟨20914437828, 20914437879⟩, ⟨-2962035827, -2962035785⟩, ⟨-9841269297, -9841269247⟩, ⟨7783639846, 7783639884⟩, ⟨-25, 25⟩, ⟨-622380694, -622380690⟩, ⟨-2051714182, -2051714176⟩⟩)
      (⟨⟨16157631631, 16157631706⟩, ⟨-4160115129, -4160115080⟩, ⟨-7833495750, -7833495716⟩, ⟨6717467302, 6717467352⟩, ⟨-19, 19⟩, ⟨-1010691404, -1010691398⟩, ⟨-1890870618, -1890870614⟩⟩)
      (⟨⟨11876619157, 11876619232⟩, ⟨-4660170648, -4660170607⟩, ⟨-5717957891, -5717957850⟩, ⟨5586601890, 5586601927⟩, ⟨-19, 19⟩, ⟨-1360161810, -1360161804⟩, ⟨-1657361960, -1657361954⟩⟩))
    (BT.of4
      (⟨⟨8235917320, 8235917395⟩, ⟨-4476335100, -4476335051⟩, ⟨-3707416915, -3707416874⟩, ⟨4401934429, 4401934479⟩, ⟨-19, 19⟩, ⟨-1657361960, -1657361954⟩, ⟨-1360161808, -1360161804⟩⟩)
      (⟨⟨5375436259, 5375436310⟩, ⟨-3684358632, -3684358590⟩, ⟨-1999838244, -1999838203⟩, ⟨3174873946, 3174873983⟩, ⟨-19, 19⟩, ⟨-1890870618, -1890870614⟩, ⟨-1010691404, -1010691398⟩⟩)
      (⟨⟨3405102600, 3405102675⟩, ⟨-2414508226, -2414508185⟩, ⟨-761103890, -761103841⟩, ⟨1917237693, 1917237731⟩, ⟨-25, 25⟩, ⟨-2051714182, -2051714176⟩, ⟨-622380694, -622380690⟩⟩)
      (⟨⟨2400635234, 2400635285⟩, ⟨-839751561, -839751528⟩, ⟨-110545418, -110545385⟩, ⟨641137389, 641137414⟩, ⟨-13, 13⟩, ⟨-2133711518, -2133711514⟩, ⟨-210152244, -210152240⟩⟩))
    (BT.of4
      (⟨⟨2400635234, 2400635285⟩, ⟨839751528, 839751561⟩, ⟨-110545418, -110545385⟩, ⟨-641137414, -641137389⟩, ⟨-13, 13⟩, ⟨-2133711518, -2133711514⟩, ⟨210152240, 210152244⟩⟩)
      (⟨⟨3405102600, 3405102675⟩, ⟨2414508185, 2414508226⟩, ⟨-761103890, -761103841⟩, ⟨-1917237731, -1917237693⟩, ⟨-25, 25⟩, ⟨-2051714182, -2051714176⟩, ⟨622380690, 622380694⟩⟩)
      (⟨⟨5375436259, 5375436310⟩, ⟨3684358590, 3684358632⟩, ⟨-1999838244, -1999838203⟩, ⟨-3174873983, -3174873946⟩, ⟨-19, 19⟩, ⟨-1890870618, -1890870614⟩, ⟨1010691398, 1010691404⟩⟩)
      (⟨⟨8235917320, 8235917395⟩, ⟨4476335051, 4476335100⟩, ⟨-3707416915, -3707416874⟩, ⟨-4401934479, -4401934429⟩, ⟨-19, 19⟩, ⟨-1657361960, -1657361954⟩, ⟨1360161804, 1360161810⟩⟩))
    (BT.of4
      (⟨⟨11876619182, 11876619232⟩, ⟨4660170607, 4660170648⟩, ⟨-5717957891, -5717957850⟩, ⟨-5586601927, -5586601890⟩, ⟨-19, 19⟩, ⟨-1360161808, -1360161804⟩, ⟨1657361954, 1657361960⟩⟩)
      (⟨⟨16157631631, 16157631706⟩, ⟨4160115080, 4160115129⟩, ⟨-7833495750, -7833495716⟩, ⟨-6717467352, -6717467302⟩, ⟨-19, 19⟩, ⟨-1010691404, -1010691398⟩, ⟨1890870614, 1890870618⟩⟩)
      (⟨⟨20914437828, 20914437879⟩, ⟨2962035785, 2962035827⟩, ⟨-9841269297, -9841269247⟩, ⟨-7783639884, -7783639846⟩, ⟨-25, 25⟩, ⟨-622380694, -622380690⟩, ⟨2051714176, 2051714182⟩⟩)
      (⟨⟨25964236341, 25964236391⟩, ⟨1115185401, 1115185450⟩, ⟨-11532338802, -11532338753⟩, ⟨-8774851723, -8774851673⟩, ⟨-31, 25⟩, ⟨-210152244, -210152240⟩, ⟨2133711514, 2133711518⟩⟩))
    (BT.of4
      (⟨⟨31112966270, 31112966320⟩, ⟨-1271520258, -1271520201⟩, ⟨-12719926821, -12719926772⟩, ⟨-9681556933, -9681556877⟩, ⟨-19, 31⟩, ⟨210152240, 210152244⟩, ⟨2133711514, 2133711518⟩⟩)
      (⟨⟨36162764782, 36162764833⟩, ⟨-4038399250, -4038399200⟩, ⟨-13255899548, -13255899507⟩, ⟨-10495023463, -10495023413⟩, ⟨-19, 19⟩, ⟨622380690, 622380694⟩, ⟨2051714176, 2051714182⟩⟩)
      (⟨⟨40919570955, 40919571030⟩, ⟨-6988313458, -6988313425⟩, ⟨-13043965669, -13043965620⟩, ⟨-11207417164, -11207417126⟩, ⟨-25, 25⟩, ⟨1010691398, 1010691404⟩, ⟨1890870614, 1890870618⟩⟩)
      (⟨⟨45200583429, 45200583504⟩, ⟨-9903249893, -9903249852⟩, ⟨-12048451672, -12048451631⟩, ⟨-11811877329, -11811877292⟩, ⟨-19, 19⟩, ⟨1360161804, 1360161810⟩, ⟨1657361954, 1657361960⟩⟩))
    (BT.of4
      (⟨⟨48841285266, 48841285341⟩, ⟨-12562748671, -12562748630⟩, ⟨-10297893415, -10297893366⟩, ⟨-12302582661, -12302582624⟩, ⟨-25, 25⟩, ⟨1657361954, 1657361960⟩, ⟨1360161804, 1360161808⟩⟩)
      (⟨⟨51701766351, 51701766402⟩, ⟨-14762594534, -14762594493⟩, ⟨-7883129449, -7883129408⟩, ⟨-12674807381, -12674807344⟩, ⟨-19, 19⟩, ⟨1890870614, 1890870618⟩, ⟨1010691398, 1010691404⟩⟩)
      (⟨⟨53672099986, 53672100061⟩, ⟨-16332164713, -16332164664⟩, ⟨-4950055100, -4950055059⟩, ⟨-12924966795, -12924966746⟩, ⟨-19, 19⟩, ⟨2051714176, 2051714182⟩, ⟨622380690, 622380694⟩⟩)
      (⟨⟨54676567376, 54676567427⟩, ⟨-17148941469, -17148941436⟩, ⟨-1687655774, -1687655741⟩, ⟨-13050651698, -13050651673⟩, ⟨-13, 13⟩, ⟨2133711514, 2133711518⟩, ⟨210152240, 210152244⟩⟩)))
  (BT.of8T
    (BT.of4
      (⟨⟨54676567376, 54676567427⟩, ⟨-17148941469, -17148941436⟩, ⟨1687655741, 1687655774⟩, ⟨-13050651698, -13050651673⟩, ⟨-13, 13⟩, ⟨2133711514, 2133711518⟩, ⟨-210152244, -210152240⟩⟩)
      (⟨⟨53672099986, 53672100061⟩, ⟨-16332164713, -16332164664⟩, ⟨4950055059, 4950055100⟩, ⟨-12924966795, -12924966746⟩, ⟨-19, 19⟩, ⟨2051714176, 2051714182⟩, ⟨-622380694, -622380690⟩⟩)
      (⟨⟨51701766351, 51701766402⟩, ⟨-14762594534, -14762594493⟩, ⟨7883129408, 7883129449⟩, ⟨-12674807381, -12674807344⟩, ⟨-19, 19⟩, ⟨1890870614, 1890870618⟩, ⟨-1010691404, -1010691398⟩⟩)
      (⟨⟨48841285266, 48841285341⟩, ⟨-12562748671, -12562748630⟩, ⟨10297893366, 10297893415⟩, ⟨-12302582661, -12302582624⟩, ⟨-25, 25⟩, ⟨1657361954, 1657361960⟩, ⟨-1360161810, -1360161804⟩⟩))
    (BT.of4
      (⟨⟨45200583429, 45200583479⟩, ⟨-9903249893, -9903249852⟩, ⟨12048451631, 12048451672⟩, ⟨-11811877329, -11811877292⟩, ⟨-19, 19⟩, ⟨1360161804, 1360161808⟩, ⟨-1657361960, -1657361954⟩⟩)
      (⟨⟨40919570955, 40919571030⟩, ⟨-6988313458, -6988313425⟩, ⟨13043965620, 13043965669⟩, ⟨-11207417164, -11207417126⟩, ⟨-25, 25⟩, ⟨1010691398, 1010691404⟩, ⟨-1890870618, -1890870614⟩⟩)
      (⟨⟨36162764782, 36162764833⟩, ⟨-4038399250, -4038399200⟩, ⟨13255899507, 13255899548⟩, ⟨-10495023463, -10495023413⟩, ⟨-19, 19⟩, ⟨622380690, 622380694⟩, ⟨-2051714182, -2051714176⟩⟩)
      (⟨⟨31112966270, 31112966320⟩, ⟨-1271520258, -1271520209⟩, ⟨12719926780, 12719926829⟩, ⟨-9681556933, -9681556877⟩, ⟨-19, 31⟩, ⟨210152240, 210152244⟩, ⟨-2133711518, -2133711514⟩⟩))
    (BT.of4
      (⟨⟨25964236341, 25964236391⟩, ⟨1115185409, 1115185458⟩, ⟨11532338745, 11532338802⟩, ⟨-8774851723, -8774851673⟩, ⟨-31, 25⟩, ⟨-210152244, -210152240⟩, ⟨-2133711518, -2133711514⟩⟩)
      (⟨⟨20914437828, 20914437879⟩, ⟨2962035785, 2962035827⟩, ⟨9841269247, 9841269297⟩, ⟨-7783639884, -7783639846⟩, ⟨-25, 25⟩, ⟨-622380694, -622380690⟩, ⟨-2051714182, -2051714176⟩⟩)
      (⟨⟨16157631631, 16157631706⟩, ⟨4160115080, 4160115129⟩, ⟨7833495716, 7833495750⟩, ⟨-6717467352, -6717467302⟩, ⟨-19, 19⟩, ⟨-1010691404, -1010691398⟩, ⟨-1890870618, -1890870614⟩⟩)
      (⟨⟨11876619157, 11876619232⟩, ⟨4660170607, 4660170648⟩, ⟨5717957850, 5717957891⟩, ⟨-5586601927, -5586601890⟩, ⟨-19, 19⟩, ⟨-1360161810, -1360161804⟩, ⟨-1657361960, -1657361954⟩⟩))
    (BT.of4
      (⟨⟨8235917320, 8235917395⟩, ⟨4476335051, 4476335100⟩, ⟨3707416874, 3707416915⟩, ⟨-4401934479, -4401934429⟩, ⟨-19, 19⟩, ⟨-1657361960, -1657361954⟩, ⟨-1360161808, -1360161804⟩⟩)
      (⟨⟨5375436259, 5375436310⟩, ⟨3684358590, 3684358632⟩, ⟨1999838203, 1999838244⟩, ⟨-3174873983, -3174873946⟩, ⟨-19, 19⟩, ⟨-1890870618, -1890870614⟩, ⟨-1010691404, -1010691398⟩⟩)
      (⟨⟨3405102600, 3405102675⟩, ⟨2414508185, 2414508226⟩, ⟨761103841, 761103890⟩, ⟨-1917237731, -1917237693⟩, ⟨-25, 25⟩, ⟨-2051714182, -2051714176⟩, ⟨-622380694, -622380690⟩⟩)
      (⟨⟨2400635234, 2400635285⟩, ⟨839751528, 839751561⟩, ⟨110545385, 110545418⟩, ⟨-641137414, -641137389⟩, ⟨-13, 13⟩, ⟨-2133711518, -2133711514⟩, ⟨-210152244, -210152240⟩⟩))
    (BT.of4
      (⟨⟨2400635234, 2400635285⟩, ⟨-839751561, -839751528⟩, ⟨110545385, 110545418⟩, ⟨641137389, 641137414⟩, ⟨-13, 13⟩, ⟨-2133711518, -2133711514⟩, ⟨210152240, 210152244⟩⟩)
      (⟨⟨3405102600, 3405102675⟩, ⟨-2414508226, -2414508185⟩, ⟨761103841, 761103890⟩, ⟨1917237693, 1917237731⟩, ⟨-25, 25⟩, ⟨-2051714182, -2051714176⟩, ⟨622380690, 622380694⟩⟩)
      (⟨⟨5375436259, 5375436310⟩, ⟨-3684358632, -3684358590⟩, ⟨1999838203, 1999838244⟩, ⟨3174873946, 3174873983⟩, ⟨-19, 19⟩, ⟨-1890870618, -1890870614⟩, ⟨1010691398, 1010691404⟩⟩)
      (⟨⟨8235917320, 8235917395⟩, ⟨-4476335100, -4476335051⟩, ⟨3707416874, 3707416915⟩, ⟨4401934429, 4401934479⟩, ⟨-19, 19⟩, ⟨-1657361960, -1657361954⟩, ⟨1360161804, 1360161810⟩⟩))
    (BT.of4
      (⟨⟨11876619182, 11876619232⟩, ⟨-4660170648, -4660170607⟩, ⟨5717957850, 5717957891⟩, ⟨5586601890, 5586601927⟩, ⟨-19, 19⟩, ⟨-1360161808, -1360161804⟩, ⟨1657361954, 1657361960⟩⟩)
      (⟨⟨16157631631, 16157631706⟩, ⟨-4160115129, -4160115080⟩, ⟨7833495716, 7833495750⟩, ⟨6717467302, 6717467352⟩, ⟨-19, 19⟩, ⟨-1010691404, -1010691398⟩, ⟨1890870614, 1890870618⟩⟩)
      (⟨⟨20914437828, 20914437879⟩, ⟨-2962035827, -2962035785⟩, ⟨9841269247, 9841269297⟩, ⟨7783639846, 7783639884⟩, ⟨-25, 25⟩, ⟨-622380694, -622380690⟩, ⟨2051714176, 2051714182⟩⟩)
      (⟨⟨25964236341, 25964236391⟩, ⟨-1115185450, -1115185401⟩, ⟨11532338753, 11532338802⟩, ⟨8774851673, 8774851723⟩, ⟨-25, 31⟩, ⟨-210152244, -210152240⟩, ⟨2133711514, 2133711518⟩⟩))
    (BT.of4
      (⟨⟨31112966270, 31112966320⟩, ⟨1271520201, 1271520258⟩, ⟨12719926772, 12719926821⟩, ⟨9681556877, 9681556933⟩, ⟨-31, 19⟩, ⟨210152240, 210152244⟩, ⟨2133711514, 2133711518⟩⟩)
      (⟨⟨36162764782, 36162764833⟩, ⟨4038399200, 4038399250⟩, ⟨13255899507, 13255899548⟩, ⟨10495023413, 10495023463⟩, ⟨-19, 19⟩, ⟨622380690, 622380694⟩, ⟨2051714176, 2051714182⟩⟩)
      (⟨⟨40919570955, 40919571030⟩, ⟨6988313425, 6988313458⟩, ⟨13043965620, 13043965669⟩, ⟨11207417126, 11207417164⟩, ⟨-25, 25⟩, ⟨1010691398, 1010691404⟩, ⟨1890870614, 1890870618⟩⟩)
      (⟨⟨45200583429, 45200583504⟩, ⟨9903249852, 9903249893⟩, ⟨12048451631, 12048451672⟩, ⟨11811877292, 11811877329⟩, ⟨-19, 19⟩, ⟨1360161804, 1360161810⟩, ⟨1657361954, 1657361960⟩⟩))
    (BT.of4
      (⟨⟨48841285266, 48841285341⟩, ⟨12562748630, 12562748671⟩, ⟨10297893366, 10297893415⟩, ⟨12302582624, 12302582661⟩, ⟨-25, 25⟩, ⟨1657361954, 1657361960⟩, ⟨1360161804, 1360161808⟩⟩)
      (⟨⟨51701766351, 51701766402⟩, ⟨14762594493, 14762594534⟩, ⟨7883129408, 7883129449⟩, ⟨12674807344, 12674807381⟩, ⟨-19, 19⟩, ⟨1890870614, 1890870618⟩, ⟨1010691398, 1010691404⟩⟩)
      (⟨⟨53672099986, 53672100061⟩, ⟨16332164664, 16332164713⟩, ⟨4950055059, 4950055100⟩, ⟨12924966746, 12924966795⟩, ⟨-19, 19⟩, ⟨2051714176, 2051714182⟩, ⟨622380690, 622380694⟩⟩)
      (⟨⟨54676567376, 54676567427⟩, ⟨17148941436, 17148941469⟩, ⟨1687655741, 1687655774⟩, ⟨13050651673, 13050651698⟩, ⟨-13, 13⟩, ⟨2133711514, 2133711518⟩, ⟨210152240, 210152244⟩⟩)))

private theorem check_intTree_12 : intTree_12 = buildIntTree 1 2 7 2 23 20 64 6 0 := by decide

def cells_12_0 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 7, 15, 15854326056, 16542642288, 10124832170,
      BT.of8T
        (BT.of8 6700 6638 6561 6468 6355 6217 6049 5844) (BT.of8 5596 5300 4950 4544 4080 3559 2983 2357)
        (BT.of8 1688 993 372 656 1389 2152 2908 3640) (BT.of8 4334 4979 5563 6074 6505 6846 7091 7237)
        (BT.of8 7279 7217 7052 6786 6425 5974 5442 4838) (BT.of8 4176 3468 2734 2002 1333 930 1124 1700)
        (BT.of8 2366 3029 3660 4242 4767 5230 5627 5959) (BT.of8 6227 6435 6587 6690 6751 6776 6772 6745)⟩))
      (BT.node
        (BT.leaf (⟨3, 7, 14, 16880993933, 15561931439, 10526969066,
      BT.of8T
        (BT.of8 6580 6529 6464 6382 6279 6151 5992 5795) (BT.of8 5553 5262 4916 4513 4050 3529 2951 2322)
        (BT.of8 1647 941 293 664 1421 2195 2960 3700) (BT.of8 4403 5056 5648 6168 6607 6957 7212 7366)
        (BT.of8 7418 7366 7210 6955 6603 6163 5643 5053) (BT.of8 4405 3715 3002 2297 1660 1238 1268 1704)
        (BT.of8 2298 2923 3530 4097 4611 5066 5459 5789) (BT.of8 6057 6266 6421 6529 6595 6628 6632 6615)⟩))
        (BT.leaf (⟨3, 6, 15, 18515520422, 17738854816, 10261132753,
      BT.of8T
        (BT.of8 6839 6678 6499 6305 6101 5886 5658 5414) (BT.of8 5149 4857 4533 4171 3766 3315 2818 2275)
        (BT.of8 1689 1069 453 419 1073 1784 2500 3206) (BT.of8 3888 4534 5132 5671 6141 6531 6835 7046)
        (BT.of8 7158 7169 7078 6884 6592 6204 5728 5173) (BT.of8 4549 3869 3153 2426 1744 1247 1220 1679)
        (BT.of8 2332 3029 3712 4357 4949 5477 5936 6322) (BT.of8 6633 6870 7035 7132 7168 7149 7083 6977)⟩))))
    (BT.node
      (BT.leaf (⟨3, 6, 14, 14141178815, 12714014711, 8199114738,
      BT.of8T
        (BT.of8 6700 6548 6379 6198 6006 5804 5589 5358) (BT.of8 5106 4826 4512 4160 3764 3323 2836 2305)
        (BT.of8 1738 1155 649 648 1198 1874 2578 3279) (BT.of8 3961 4609 5211 5755 6230 6628 6939 7158)
        (BT.of8 7279 7299 7217 7034 6752 6376 5913 5371) (BT.of8 4763 4102 3409 2711 2063 1578 1457 1770)
        (BT.of8 2330 2972 3621 4243 4819 5335 5785 6165) (BT.of8 6471 6705 6869 6967 7005 6989 6928 6829)⟩))
      (BT.node
        (BT.leaf (⟨3, 7, 13, 12798327544, 9826408148, 8765525084,
      BT.of8T
        (BT.of8 6359 6318 6262 6190 6097 5978 5827 5637) (BT.of8 5403 5117 4776 4377 3918 3400 2827 2204)
        (BT.of8 1544 881 463 909 1637 2402 3165 3906) (BT.of8 4612 5270 5866 6392 6837 7193 7454 7615)
        (BT.of8 7673 7627 7479 7230 6886 6453 5940 5358) (BT.of8 4718 4037 3333 2634 1991 1507 1369 1643)
        (BT.of8 2150 2729 3310 3861 4365 4813 5202 5529) (BT.of8 5796 6006 6163 6274 6345 6383 6395 6385)⟩))
        (BT.leaf (⟨3, 7, 12, 10304942883, 4795575764, 7915535795,
      BT.of8T
        (BT.of8 6062 6027 5978 5912 5827 5715 5571 5387) (BT.of8 5158 4878 4542 4148 3694 3183 2618 2010)
        (BT.of8 1383 821 711 1236 1952 2709 3468 4209) (BT.of8 4915 5574 6172 6700 7148 7507 7771 7935)
        (BT.of8 7996 7954 7808 7562 7220 6789 6278 5697) (BT.of8 5057 4374 3666 2956 2284 1724 1422 1521)
        (BT.of8 1928 2462 3019 3557 4053 4497 4883 5208) (BT.of8 5475 5685 5843 5956 6030 6071 6087 6082)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 6, 13, 11175465474, 7927450312, 6960380695,
      BT.of8T
        (BT.of8 6462 6318 6159 5988 5807 5617 5415 5196) (BT.of8 4956 4688 4386 4045 3662 3233 2762 2252)
        (BT.of8 1720 1208 862 974 1477 2120 2805 3497) (BT.of8 4175 4822 5425 5971 6451 6853 7169 7394)
        (BT.of8 7521 7547 7472 7296 7022 6654 6199 5667) (BT.of8 5068 4418 3735 3047 2399 1879 1640 1795)
        (BT.of8 2244 2823 3436 4034 4593 5098 5540 5914) (BT.of8 6216 6448 6611 6709 6748 6736 6678 6585)⟩))
      (BT.node
        (BT.leaf (⟨3, 6, 12, 9573415889, 3668785753, 6426643223,
      BT.of8T
        (BT.of8 6154 6015 5862 5698 5526 5345 5152 4943) (BT.of8 4713 4456 4165 3836 3465 3052 2599 2119)
        (BT.of8 1637 1225 1059 1297 1812 2444 3120 3806) (BT.of8 4481 5126 5729 6277 6758 7162 7481 7708)
        (BT.of8 7838 7868 7796 7623 7352 6987 6534 6004) (BT.of8 5407 4756 4071 3374 2704 2126 1763 1752)
        (BT.of8 2080 2593 3170 3748 4295 4792 5228 5598) (BT.of8 5898 6128 6291 6389 6429 6418 6363 6272)⟩))
        (BT.leaf (⟨3, 5, 15, 15115935406, 14612020861, 8451363994,
      BT.of8T
        (BT.of8 7150 6910 6639 6345 6037 5720 5399 5076) (BT.of8 4751 4422 4085 3735 3366 2974 2554 2106)
        (BT.of8 1635 1159 750 671 1052 1614 2231 2864) (BT.of8 3494 4106 4687 5225 5708 6126 6470 6731)
        (BT.of8 6902 6979 6957 6836 6616 6299 5889 5394) (BT.of8 4822 4185 3499 2789 2098 1526 1304 1602)
        (BT.of8 2210 2919 3643 4343 4999 5596 6124 6576) (BT.of8 6948 7238 7444 7569 7616 7590 7499 7349)⟩))))
    (BT.node
      (BT.node
        (BT.leaf (⟨3, 5, 14, 12144537286, 10631493018, 6833766978,
      BT.of8T
        (BT.of8 6995 6762 6499 6215 5918 5615 5309 5002) (BT.of8 4695 4384 4066 3735 3386 3015 2619 2200)
        (BT.of8 1769 1355 1039 993 1287 1781 2359 2970) (BT.of8 3587 4192 4770 5307 5792 6213 6561 6828)
        (BT.of8 7006 7090 7078 6966 6756 6450 6053 5572) (BT.of8 5016 4398 3736 3055 2400 1859 1603 1775)
        (BT.of8 2272 2912 3593 4263 4898 5478 5994 6436) (BT.of8 6800 7084 7285 7407 7453 7427 7337 7190)⟩))
        (BT.leaf (⟨3, 4, 15, 12432996200, 12243259960, 7473701686,
      BT.of8T
        (BT.of8 7566 7283 6950 6578 6178 5760 5333 4905) (BT.of8 4484 4073 3677 3293 2922 2560 2205 1858)
        (BT.of8 1529 1246 1074 1100 1341 1729 2197 2709) (BT.of8 3241 3776 4300 4800 5264 5679 6036 6324)
        (BT.of8 6536 6663 6702 6647 6496 6251 5912 5484) (BT.of8 4974 4390 3748 3065 2375 1752 1368 1476)
        (BT.of8 2004 2706 3456 4201 4914 5575 6173 6697) (BT.of8 7139 7496 7763 7939 8027 8028 7947 7790)⟩)))
      (BT.node
        (BT.leaf (⟨3, 4, 14, 10784186631, 9204246471, 6183778792,
      BT.of8T
        (BT.of8 7404 7124 6795 6429 6037 5630 5216 4804) (BT.of8 4402 4014 3643 3289 2950 2624 2311 2013)
        (BT.of8 1740 1521 1401 1431 1629 1961 2384 2862) (BT.of8 3370 3888 4401 4893 5352 5765 6122 6413)
        (BT.of8 6628 6761 6805 6757 6616 6380 6053 5638) (BT.of8 5143 4578 3958 3304 2651 2070 1698 1719)
        (BT.of8 2128 2748 3446 4155 4842 5484 6066 6577) (BT.of8 7009 7357 7617 7787 7870 7868 7785 7628)⟩))
        (BT.leaf (⟨3, 5, 13, 10273656535, 6667258209, 5927650510,
      BT.of8T
        (BT.of8 6746 6518 6261 5986 5700 5408 5116 4825) (BT.of8 4535 4242 3944 3633 3307 2961 2595 2214)
        (BT.of8 1836 1500 1292 1323 1612 2072 2622 3214) (BT.of8 3818 4415 4988 5524 6009 6432 6783 7053)
        (BT.of8 7236 7326 7319 7215 7012 6715 6326 5855) (BT.of8 5309 4703 4053 3384 2737 2183 1852 1882)
        (BT.of8 2253 2813 3445 4084 4697 5262 5765 6199) (BT.of8 6556 6834 7032 7152 7196 7170 7081 6937)⟩)))))

private theorem check_cells_12_0 : cells_12_0.all (checkCell 64 7 2 29 200 intTree_12) = true := by decide

def cells_12_1 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 5, 12, 9220688335, 2812042552, 5517188742,
      BT.of8T
        (BT.of8 6431 6205 5954 5684 5405 5122 4840 4561) (BT.of8 4285 4009 3728 3438 3135 2816 2483 2148)
        (BT.of8 1833 1590 1497 1620 1946 2409 2952 3536) (BT.of8 4133 4725 5296 5830 6314 6738 7090 7362)
        (BT.of8 7548 7641 7637 7536 7337 7042 6658 6189) (BT.of8 5646 5042 4391 3718 3056 2461 2037 1919)
        (BT.of8 2153 2627 3210 3821 4415 4968 5464 5891) (BT.of8 6244 6519 6715 6833 6876 6851 6762 6619)⟩))
      (BT.node
        (BT.leaf (⟨3, 4, 13, 9648827205, 5729787221, 5425296145,
      BT.of8T
        (BT.of8 7149 6870 6545 6185 5800 5402 5000 4604) (BT.of8 4220 3855 3510 3187 2884 2600 2335 2093)
        (BT.of8 1887 1741 1690 1762 1965 2281 2681 3138) (BT.of8 3627 4132 4634 5118 5573 5984 6340 6632)
        (BT.of8 6849 6986 7035 6993 6858 6630 6311 5906) (BT.of8 5421 4869 4262 3623 2984 2406 1995 1901)
        (BT.of8 2175 2699 3337 4007 4667 5289 5857 6356) (BT.of8 6779 7119 7373 7539 7618 7613 7529 7371)⟩))
        (BT.leaf (⟨4, 9, 25, 9198925416, 3194986131, 5201410042,
      BT.of8T
        (BT.of8 6806 6538 6229 5890 5532 5166 4799 4440) (BT.of8 4095 3767 3457 3163 2883 2615 2361 2127)
        (BT.of8 1930 1798 1769 1873 2112 2463 2895 3380) (BT.of8 3895 4420 4940 5438 5902 6319 6677 6967)
        (BT.of8 7180 7308 7347 7293 7145 6903 6570 6152) (BT.of8 5655 5092 4475 3828 3181 2588 2142 1980)
        (BT.of8 2173 2633 3226 3862 4494 5090 5633 6110) (BT.of8 6511 6831 7066 7217 7284 7270 7181 7024)⟩))))
    (BT.node
      (BT.leaf (⟨4, 9, 24, 8966863333, 1366144543, 5111671209,
      BT.of8T
        (BT.of8 6638 6370 6062 5724 5368 5004 4641 4287) (BT.of8 3948 3628 3327 3046 2782 2534 2304 2100)
        (BT.of8 1940 1851 1866 2005 2266 2628 3065 3550) (BT.of8 4065 4589 5107 5605 6068 6484 6843 7133)
        (BT.of8 7346 7475 7514 7461 7314 7073 6740 6322) (BT.of8 5825 5261 4643 3991 3335 2723 2238 2009)
        (BT.of8 2129 2537 3101 3722 4344 4934 5473 5947) (BT.of8 6346 6665 6899 7049 7116 7102 7012 6855)⟩))
      (BT.node
        (BT.leaf (⟨4, 8, 25, 9073957488, 2854283636, 5087020527,
      BT.of8T
        (BT.of8 7024 6739 6404 6030 5628 5210 4788 4371) (BT.of8 3971 3595 3250 2939 2664 2427 2228 2072)
        (BT.of8 1967 1927 1967 2097 2317 2619 2987 3406) (BT.of8 3858 4328 4801 5263 5701 6101 6452 6744)
        (BT.of8 6967 7112 7174 7148 7031 6822 6523 6139) (BT.of8 5674 5140 4549 3920 3282 2685 2213 2000)
        (BT.of8 2139 2570 3157 3803 4454 5077 5649 6158) (BT.of8 6593 6945 7212 7390 7480 7483 7404 7248)⟩))
        (BT.leaf (⟨4, 8, 24, 8924637488, 1052663056, 5003128150,
      BT.of8T
        (BT.of8 6855 6571 6236 5863 5462 5046 4626 4214) (BT.of8 3820 3452 3118 2822 2567 2354 2185 2063)
        (BT.of8 1996 1995 2071 2229 2468 2781 3155 3576) (BT.of8 4028 4497 4969 5430 5867 6267 6618 6910)
        (BT.of8 7133 7278 7341 7315 7199 6991 6693 6309) (BT.of8 5845 5310 4718 4086 3441 2827 2322 2047)
        (BT.of8 2112 2487 3041 3669 4308 4924 5492 5997) (BT.of8 6429 6780 7046 7223 7312 7315 7235 7080)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 7, 11, 9211609328, 601114028, 7920763163,
      BT.of8T
        (BT.of8 5725 5692 5646 5583 5501 5393 5252 5073) (BT.of8 4847 4571 4239 3848 3399 2894 2339 1750)
        (BT.of8 1170 772 956 1562 2288 3047 3806 4547) (BT.of8 5253 5912 6511 7040 7487 7846 8110 8274)
        (BT.of8 8334 8290 8143 7895 7551 7118 6603 6016) (BT.of8 5370 4678 3956 3225 2514 1877 1425 1342)
        (BT.of8 1646 2142 2686 3220 3715 4158 4544 4870) (BT.of8 5136 5346 5504 5617 5690 5732 5748 5744)⟩))
      (BT.node
        (BT.leaf (⟨3, 7, 10, 8752875871, 3030276381, 8600215744,
      BT.of8T
        (BT.of8 5398 5362 5312 5247 5163 5054 4913 4733) (BT.of8 4508 4232 3901 3511 3064 2562 2013 1439)
        (BT.of8 916 743 1173 1851 2597 3364 4126 4868) (BT.of8 5574 6233 6830 7357 7802 8159 8420 8580)
        (BT.of8 8636 8588 8436 8183 7833 7392 6870 6274) (BT.of8 5618 4912 4173 3417 2667 1960 1379 1114)
        (BT.of8 1323 1805 2356 2897 3399 3848 4238 4566) (BT.of8 4833 5042 5199 5309 5379 5417 5429 5421)⟩))
        (BT.leaf (⟨3, 6, 11, 8806183724, 210574703, 6405968561,
      BT.of8T
        (BT.of8 5815 5677 5526 5364 5195 5018 4830 4627) (BT.of8 4404 4154 3871 3551 3191 2791 2359 1911)
        (BT.of8 1491 1205 1225 1583 2137 2780 3459 4145) (BT.of8 4820 5465 6068 6616 7097 7501 7820 8047)
        (BT.of8 8177 8207 8134 7960 7687 7319 6864 6329) (BT.of8 5726 5067 4369 3652 2947 2304 1819 1643)
        (BT.of8 1846 2298 2850 3417 3959 4454 4889 5259) (BT.of8 5559 5789 5952 6050 6090 6079 6024 5933)⟩))))
    (BT.node
      (BT.leaf (⟨3, 6, 10, 8517951188, 3709233717, 6859600340,
      BT.of8T
        (BT.of8 5497 5354 5198 5033 4861 4681 4492 4288) (BT.of8 4065 3816 3536 3219 2865 2474 2058 1641)
        (BT.of8 1290 1149 1349 1816 2417 3080 3769 4461) (BT.of8 5138 5785 6388 6935 7415 7818 8135 8360)
        (BT.of8 8487 8512 8436 8257 7978 7605 7142 6598) (BT.of8 5984 5312 4595 3853 3109 2402 1807 1473)
        (BT.of8 1554 1965 2512 3084 3632 4134 4574 4948) (BT.of8 5251 5484 5647 5745 5784 5771 5713 5618)⟩))
      (BT.node
        (BT.leaf (⟨2, 3, 4, 8395553081, 7326877963, 9780922421,
      BT.of8T
        (BT.of8 5087 4981 4863 4734 4594 4440 4267 4070) (BT.of8 3840 3573 3261 2902 2493 2038 1545 1049)
        (BT.of8 694 843 1394 2073 2799 3542 4285 5012) (BT.of8 5710 6365 6967 7503 7963 8338 8622 8807)
        (BT.of8 8891 8870 8745 8517 8189 7767 7257 6669) (BT.of8 6012 5299 4541 3754 2955 2168 1440 915)
        (BT.of8 950 1452 2061 2659 3212 3705 4132 4490) (BT.of8 4777 4996 5150 5245 5288 5285 5246 5177)⟩))
        (BT.leaf (⟨4, 11, 23, 8840774029, 188209679, 5646314520,
      BT.of8T
        (BT.of8 6092 5887 5658 5416 5166 4914 4662 4410) (BT.of8 4157 3898 3628 3343 3038 2714 2374 2034)
        (BT.of8 1728 1521 1503 1719 2123 2643 3227 3841) (BT.of8 4462 5071 5653 6194 6681 7102 7449 7713)
        (BT.of8 7886 7965 7945 7826 7609 7296 6893 6406) (BT.of8 5845 5223 4556 3863 3175 2544 2056 1850)
        (BT.of8 2005 2431 2985 3575 4150 4685 5163 5574) (BT.of8 5912 6174 6359 6469 6509 6484 6400 6267)⟩)))))

private theorem check_cells_12_1 : cells_12_1.all (checkCell 64 7 2 29 200 intTree_12) = true := by decide

def cells_12_2 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨4, 11, 22, 8699374820, 1615992747, 5732688268,
      BT.of8T
        (BT.of8 5925 5718 5489 5246 4996 4744 4492 4242) (BT.of8 3991 3735 3470 3190 2893 2578 2253 1935)
        (BT.of8 1666 1515 1563 1831 2263 2797 3388 4006) (BT.of8 4629 5239 5822 6362 6849 7271 7617 7880)
        (BT.of8 8053 8131 8110 7990 7771 7457 7051 6561) (BT.of8 5996 5369 4694 3990 3286 2625 2087 1805)
        (BT.of8 1892 2282 2821 3406 3980 4515 4994 5406) (BT.of8 5745 6007 6193 6304 6344 6318 6234 6100)⟩))
      (BT.node
        (BT.leaf (⟨4, 10, 23, 8838017789, 136318419, 5320317914,
      BT.of8T
        (BT.of8 6267 6025 5753 5460 5155 4848 4543 4246) (BT.of8 3958 3678 3404 3132 2859 2584 2311 2053)
        (BT.of8 1838 1711 1725 1908 2241 2684 3198 3752) (BT.of8 4325 4897 5452 5976 6456 6879 7236 7516)
        (BT.of8 7713 7819 7831 7746 7565 7288 6919 6466) (BT.of8 5936 5340 4694 4017 3338 2703 2196 1944)
        (BT.of8 2045 2439 2986 3586 4182 4743 5251 5692) (BT.of8 6059 6348 6555 6682 6732 6708 6617 6467)⟩))
        (BT.leaf (⟨4, 10, 22, 8764229372, 1924328076, 5400661454,
      BT.of8T
        (BT.of8 6100 5858 5585 5291 4985 4677 4373 4077) (BT.of8 3791 3515 3246 2981 2718 2456 2202 1971)
        (BT.of8 1793 1716 1784 2011 2373 2833 3355 3915) (BT.of8 4490 5064 5620 6144 6624 7048 7404 7684)
        (BT.of8 7880 7986 7997 7911 7728 7450 7079 6623) (BT.of8 6089 5489 4836 4148 3454 2793 2240 1917)
        (BT.of8 1946 2298 2826 3419 4012 4573 5081 5523) (BT.of8 5891 6180 6389 6516 6566 6543 6452 6301)⟩))))
    (BT.node
      (BT.leaf (⟨3, 5, 10, 8732848836, 4333842151, 5855802457,
      BT.of8T
        (BT.of8 5780 5551 5296 5023 4740 4457 4176 3901) (BT.of8 3633 3369 3106 2840 2569 2295 2026 1787)
        (BT.of8 1621 1588 1732 2045 2484 3006 3579 4178) (BT.of8 4784 5380 5953 6488 6973 7396 7748 8019)
        (BT.of8 8202 8292 8285 8180 7975 7674 7281 6801) (BT.of8 6244 5620 4942 4228 3502 2799 2184 1778)
        (BT.of8 1733 2053 2573 3162 3751 4304 4802 5233) (BT.of8 5590 5868 6067 6187 6232 6206 6117 5972)⟩))
      (BT.node
        (BT.leaf (⟨4, 9, 23, 8857400977, 445658865, 5106767205,
      BT.of8T
        (BT.of8 6468 6200 5892 5554 5198 4835 4473 4122) (BT.of8 3787 3473 3181 2911 2662 2433 2227 2053)
        (BT.of8 1931 1886 1945 2121 2407 2784 3228 3718) (BT.of8 4234 4759 5278 5775 6238 6655 7013 7303)
        (BT.of8 7516 7645 7685 7632 7484 7242 6909 6490) (BT.of8 5992 5425 4802 4143 3475 2841 2315 2019)
        (BT.of8 2065 2423 2960 3567 4182 4768 5305 5778) (BT.of8 6176 6494 6729 6879 6945 6931 6842 6685)⟩))
        (BT.leaf (⟨4, 9, 22, 8855153156, 2228242881, 5184982866,
      BT.of8T
        (BT.of8 6302 6033 5724 5386 5029 4665 4303 3952) (BT.of8 3619 3309 3023 2761 2525 2313 2130 1988)
        (BT.of8 1904 1904 2007 2219 2532 2926 3381 3877) (BT.of8 4397 4925 5444 5943 6407 6823 7181 7471)
        (BT.of8 7684 7813 7852 7798 7649 7406 7071 6649) (BT.of8 6148 5576 4948 4280 3597 2939 2372 2010)
        (BT.of8 1983 2291 2805 3402 4013 4598 5135 5608) (BT.of8 6007 6326 6562 6712 6779 6765 6677 6519)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨4, 8, 23, 8886870939, 748200271, 5001568161,
      BT.of8T
        (BT.of8 6685 6400 6066 5693 5292 4876 4458 4048) (BT.of8 3657 3295 2970 2687 2450 2261 2121 2034)
        (BT.of8 2006 2045 2156 2344 2605 2933 3316 3741) (BT.of8 4196 4667 5139 5601 6037 6437 6788 7080)
        (BT.of8 7303 7449 7511 7486 7369 7161 6863 6478) (BT.of8 6012 5475 4879 4241 3586 2954 2412 2075)
        (BT.of8 2066 2384 2907 3519 4149 4760 5325 5829) (BT.of8 6260 6610 6875 7052 7141 7144 7065 6910)⟩))
      (BT.node
        (BT.leaf (⟨4, 8, 22, 8960349976, 2535650875, 5080719588,
      BT.of8T
        (BT.of8 6519 6235 5899 5525 5124 4707 4288 3877) (BT.of8 3488 3129 2810 2537 2316 2149 2038 1987)
        (BT.of8 1998 2075 2223 2441 2725 3069 3463 3897) (BT.of8 4356 4830 5305 5768 6205 6605 6957 7248)
        (BT.of8 7471 7617 7679 7653 7535 7326 7026 6639) (BT.of8 6171 5630 5029 4383 3715 3061 2482 2085)
        (BT.of8 2001 2263 2758 3357 3982 4590 5155 5659) (BT.of8 6090 6441 6707 6885 6975 6978 6899 6744)⟩))
        (BT.leaf (⟨3, 4, 10, 9146072061, 4981929027, 5399752511,
      BT.of8T
        (BT.of8 6184 5905 5579 5219 4835 4439 4043 3658) (BT.of8 3294 2960 2662 2404 2192 2029 1919 1871)
        (BT.of8 1892 1993 2175 2438 2772 3167 3611 4089) (BT.of8 4589 5096 5599 6084 6538 6948 7305 7596)
        (BT.of8 7814 7951 8001 7959 7824 7594 7273 6863) (BT.of8 6372 5807 5180 4507 3809 3117 2486 2015)
        (BT.of8 1850 2063 2538 3129 3748 4348 4903 5395) (BT.of8 5815 6153 6407 6573 6653 6648 6564 6407)⟩))))
    (BT.node
      (BT.node
        (BT.leaf (⟨2, 2, 4, 9594033528, 9014675130, 6873261944,
      BT.of8T
        (BT.of8 5685 5419 5113 4778 4425 4064 3703 3352) (BT.of8 3015 2698 2402 2130 1885 1676 1519 1444)
        (BT.of8 1482 1651 1940 2325 2783 3293 3839 4407) (BT.of8 4983 5553 6104 6624 7101 7523 7880 8162)
        (BT.of8 8361 8472 8488 8407 8228 7952 7581 7120) (BT.of8 6576 5958 5277 4546 3784 3014 2279 1667)
        (BT.of8 1372 1568 2090 2721 3360 3966 4516 4996) (BT.of8 5399 5719 5953 6101 6166 6150 6060 5902)⟩))
        (BT.leaf (⟨2, 3, 3, 10257804441, 6069120208, 17640344068,
      BT.of8T
        (BT.of8 5131 4996 4847 4687 4515 4330 4127 3901) (BT.of8 3645 3353 3019 2638 2207 1724 1190 617)
        (BT.of8 196 749 1447 2177 2925 3676 4420 5144) (BT.of8 5836 6484 7075 7600 8047 8409 8678 8848)
        (BT.of8 8916 8879 8737 8491 8145 7704 7176 6567) (BT.of8 5889 5153 4370 3554 2717 1876 1051 342)
        (BT.of8 677 1400 2097 2741 3322 3834 4273 4637) (BT.of8 4928 5146 5296 5383 5413 5396 5337 5246)⟩)))
      (BT.node
        (BT.leaf (⟨2, 3, 2, 10376353410, 222672912, 12175757057,
      BT.of8T
        (BT.of8 5673 5523 5357 5179 4988 4783 4561 4316) (BT.of8 4045 3740 3396 3009 2578 2103 1592 1071)
        (BT.of8 660 751 1294 1967 2683 3413 4140 4848) (BT.of8 5525 6159 6736 7247 7681 8029 8285 8442)
        (BT.of8 8497 8447 8292 8034 7676 7224 6684 6065) (BT.of8 5377 4631 3840 3015 2173 1330 536 487)
        (BT.of8 1226 1974 2679 3328 3913 4428 4868 5234) (BT.of8 5523 5740 5887 5970 5996 5971 5904 5802)⟩))
        (BT.leaf (⟨2, 2, 3, 10664667844, 10704052708, 10724281398,
      BT.of8T
        (BT.of8 5803 5527 5207 4853 4475 4082 3683 3285) (BT.of8 2894 2512 2142 1786 1447 1135 887 788)
        (BT.of8 922 1243 1671 2165 2702 3270 3859 4457) (BT.of8 5055 5639 6200 6725 7203 7623 7976 8251)
        (BT.of8 8441 8541 8545 8450 8255 7961 7571 7089) (BT.of8 6521 5876 5164 4396 3586 2751 1917 1147)
        (BT.of8 731 1130 1843 2585 3294 3947 4532 5041) (BT.of8 5465 5803 6051 6211 6283 6273 6184 6025)⟩)))))

private theorem check_cells_12_2 : cells_12_2.all (checkCell 64 7 2 29 200 intTree_12) = true := by decide

def cells_12_3 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 2, 2, 11078985920, 2530188769, 16445468848,
      BT.of8T
        (BT.of8 6379 6100 5775 5414 5026 4620 4204 3785) (BT.of8 3366 2952 2541 2132 1721 1306 885 474)
        (BT.of8 288 654 1159 1706 2281 2877 3486 4098) (BT.of8 4704 5295 5858 6382 6858 7274 7620 7888)
        (BT.of8 8070 8160 8153 8047 7840 7534 7131 6635) (BT.of8 6053 5393 4665 3879 3048 2187 1318 522)
        (BT.of8 644 1447 2269 3057 3793 4465 5064 5584) (BT.of8 6018 6363 6617 6782 6858 6850 6762 6603)⟩))
      (BT.node
        (BT.leaf (⟨3, 7, 3, 11506508985, 6143096262, 10160094410,
      BT.of8T
        (BT.of8 6093 5995 5882 5754 5609 5443 5251 5027) (BT.of8 4766 4461 4109 3708 3259 2765 2238 1704)
        (BT.of8 1236 1029 1281 1837 2509 3220 3935 4632) (BT.of8 5297 5913 6469 6953 7357 7671 7889 8006)
        (BT.of8 8020 7929 7735 7438 7046 6562 5997 5357) (BT.of8 4656 3903 3113 2299 1479 697 420 1085)
        (BT.of8 1826 2538 3202 3808 4349 4822 5225 5557) (BT.of8 5820 6018 6156 6239 6276 6272 6237 6175)⟩))
        (BT.leaf (⟨3, 7, 2, 13374737300, 10945705192, 10373779288,
      BT.of8T
        (BT.of8 6385 6292 6185 6062 5921 5759 5570 5348) (BT.of8 5088 4783 4431 4028 3575 3075 2535 1973)
        (BT.of8 1435 1050 1086 1546 2188 2887 3598 4294) (BT.of8 4958 5574 6131 6617 7022 7338 7558 7678)
        (BT.of8 7694 7606 7414 7121 6731 6251 5688 5053) (BT.of8 4354 3604 2816 2003 1182 407 555 1318)
        (BT.of8 2073 2788 3453 4058 4600 5073 5476 5809) (BT.of8 6074 6275 6416 6503 6544 6546 6516 6460)⟩))))
    (BT.node
      (BT.leaf (⟨3, 6, 3, 13609281493, 7892352946, 13122542242,
      BT.of8T
        (BT.of8 6302 6109 5895 5664 5422 5169 4905 4627) (BT.of8 4331 4013 3667 3289 2874 2420 1931 1416)
        (BT.of8 912 603 859 1437 2102 2796 3496 4185) (BT.of8 4851 5480 6060 6580 7029 7399 7681 7868)
        (BT.of8 7955 7940 7821 7598 7274 6853 6342 5746) (BT.of8 5077 4345 3560 2736 1887 1033 283 765)
        (BT.of8 1575 2364 3109 3799 4425 4981 5461 5862) (BT.of8 6184 6427 6593 6687 6714 6682 6597 6467)⟩))
      (BT.node
        (BT.leaf (⟨3, 6, 2, 14378663706, 11782325447, 12024180006,
      BT.of8T
        (BT.of8 6582 6394 6185 5961 5724 5476 5217 4943) (BT.of8 4651 4335 3991 3614 3198 2743 2249 1722)
        (BT.of8 1180 704 646 1129 1774 2461 3158 3847) (BT.of8 4512 5141 5721 6242 6692 7063 7346 7535)
        (BT.of8 7624 7611 7494 7274 6953 6535 6027 5436) (BT.of8 4770 4042 3262 2445 1606 777 352 1056)
        (BT.of8 1863 2647 3388 4074 4697 5250 5727 6127) (BT.of8 6447 6690 6856 6951 6980 6950 6868 6743)⟩))
        (BT.leaf (⟨3, 7, 1, 14556746290, 14579814150, 10431994960,
      BT.of8T
        (BT.of8 6596 6513 6414 6299 6166 6010 5826 5609) (BT.of8 5351 5048 4695 4291 3833 3324 2768 2179)
        (BT.of8 1580 1051 854 1219 1851 2556 3274 3977) (BT.of8 4647 5270 5833 6325 6736 7058 7284 7410)
        (BT.of8 7433 7351 7165 6879 6496 6023 5467 4838) (BT.of8 4147 3405 2625 1822 1021 354 749 1503)
        (BT.of8 2250 2960 3620 4222 4761 5233 5636 5969) (BT.of8 6236 6440 6584 6677 6724 6733 6711 6664)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 7, 0, 13696306225, 15247629892, 9519629702,
      BT.of8T
        (BT.of8 6705 6632 6544 6440 6316 6168 5992 5780) (BT.of8 5526 5226 4874 4468 4006 3489 2921 2309)
        (BT.of8 1665 1031 604 893 1557 2287 3023 3741) (BT.of8 4423 5057 5629 6131 6551 6882 7117 7252)
        (BT.of8 7284 7212 7036 6759 6386 5923 5378 4761) (BT.of8 4082 3355 2594 1822 1084 609 947 1632)
        (BT.of8 2349 3042 3691 4285 4819 5287 5688 6021) (BT.of8 6289 6495 6644 6742 6796 6812 6799 6762)⟩))
      (BT.node
        (BT.leaf (⟨3, 6, 1, 15730430470, 15149295146, 11072736983,
      BT.of8T
        (BT.of8 6777 6597 6396 6180 5952 5713 5462 5196) (BT.of8 4910 4600 4260 3885 3471 3015 2515 1976)
        (BT.of8 1405 831 451 799 1442 2135 2838 3531) (BT.of8 4200 4834 5418 5944 6398 6774 7062 7255)
        (BT.of8 7350 7343 7232 7018 6704 6293 5792 5209) (BT.of8 4553 3835 3068 2268 1461 731 638 1314)
        (BT.of8 2093 2861 3591 4269 4885 5432 5906 6302) (BT.of8 6621 6862 7028 7124 7155 7128 7051 6931)⟩))
        (BT.leaf (⟨3, 6, 0, 18675209954, 18361407852, 11183886890,
      BT.of8T
        (BT.of8 6866 6695 6504 6299 6082 5854 5614 5358) (BT.of8 5082 4780 4447 4077 3665 3210 2709 2164)
        (BT.of8 1577 958 360 502 1174 1884 2597 3298) (BT.of8 3975 4615 5207 5739 6201 6584 6879 7081)
        (BT.of8 7184 7185 7083 6879 6574 6174 5685 5114) (BT.of8 4472 3772 3027 2261 1516 931 941 1524)
        (BT.of8 2252 2991 3702 4366 4972 5511 5978 6369) (BT.of8 6685 6924 7090 7187 7220 7197 7125 7012)⟩))))
    (BT.node
      (BT.leaf (⟨2, 2, 1, 18910139723, 13063735287, 18035710196,
      BT.of8T
        (BT.of8 7020 6742 6419 6060 5676 5274 4861 4445) (BT.of8 4030 3617 3205 2794 2379 1954 1516 1061)
        (BT.of8 588 177 511 1058 1639 2238 2850 3464) (BT.of8 4072 4662 5224 5748 6221 6635 6979 7244)
        (BT.of8 7423 7510 7501 7392 7182 6874 6469 5971) (BT.of8 5388 4728 4000 3216 2389 1540 722 509)
        (BT.of8 1262 2104 2931 3719 4453 5123 5720 6237) (BT.of8 6668 7011 7263 7425 7499 7490 7402 7243)⟩))
      (BT.node
        (BT.leaf (⟨2, 2, 0, 18040587167, 16951077358, 11507774804,
      BT.of8T
        (BT.of8 7375 7103 6788 6440 6068 5681 5287 4891) (BT.of8 4497 4105 3716 3326 2932 2528 2109 1672)
        (BT.of8 1219 765 427 603 1103 1675 2273 2881) (BT.of8 3484 4073 4636 5161 5638 6055 6404 6674)
        (BT.of8 6860 6955 6953 6854 6655 6358 5965 5482) (BT.of8 4916 4276 3573 2823 2052 1319 858 1133)
        (BT.of8 1838 2630 3422 4184 4898 5551 6133 6636) (BT.of8 7056 7388 7632 7787 7856 7843 7754 7595)⟩))
        (BT.leaf (⟨2, 1, 7, 9594033527, 9014675130, 6873261944,
      BT.of8T
        (BT.of8 8162 7880 7523 7101 6624 6104 5553 4983) (BT.of8 4407 3839 3293 2783 2325 1940 1651 1482)
        (BT.of8 1444 1519 1676 1885 2130 2402 2698 3015) (BT.of8 3352 3703 4064 4425 4778 5113 5419 5685)
        (BT.of8 5902 6060 6150 6166 6101 5953 5719 5399) (BT.of8 4996 4516 3966 3360 2721 2090 1568 1372)
        (BT.of8 1667 2279 3014 3784 4546 5277 5958 6576) (BT.of8 7120 7581 7952 8228 8407 8488 8472 8361)⟩)))))

private theorem check_cells_12_3 : cells_12_3.all (checkCell 64 7 2 29 200 intTree_12) = true := by decide

def cells_12_4 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 3, 13, 9146072061, 4981929027, 5399752511,
      BT.of8T
        (BT.of8 7596 7305 6948 6538 6084 5599 5096 4589) (BT.of8 4089 3611 3167 2772 2438 2175 1993 1892)
        (BT.of8 1871 1919 2029 2192 2404 2662 2960 3294) (BT.of8 3658 4043 4439 4835 5219 5579 5905 6184)
        (BT.of8 6407 6564 6648 6653 6573 6407 6153 5815) (BT.of8 5395 4903 4348 3748 3129 2538 2063 1850)
        (BT.of8 2015 2486 3117 3809 4507 5180 5807 6372) (BT.of8 6863 7273 7594 7824 7959 8001 7951 7814)⟩))
      (BT.node
        (BT.leaf (⟨4, 7, 25, 8960349976, 2535650875, 5080719589,
      BT.of8T
        (BT.of8 7248 6957 6605 6205 5768 5305 4830 4356) (BT.of8 3897 3463 3069 2725 2441 2223 2075 1998)
        (BT.of8 1987 2038 2149 2316 2537 2810 3129 3488) (BT.of8 3877 4288 4707 5124 5525 5899 6235 6519)
        (BT.of8 6744 6899 6978 6975 6885 6707 6441 6090) (BT.of8 5659 5155 4590 3982 3357 2758 2263 2001)
        (BT.of8 2085 2482 3061 3715 4383 5029 5630 6171) (BT.of8 6639 7026 7326 7535 7653 7679 7617 7471)⟩))
        (BT.leaf (⟨4, 7, 24, 8886870938, 748200271, 5001568161,
      BT.of8T
        (BT.of8 7080 6788 6437 6037 5601 5139 4667 4196) (BT.of8 3741 3316 2933 2605 2344 2156 2045 2006)
        (BT.of8 2034 2121 2261 2450 2687 2970 3295 3657) (BT.of8 4048 4458 4876 5292 5693 6066 6400 6685)
        (BT.of8 6910 7065 7144 7141 7052 6875 6610 6260) (BT.of8 5829 5325 4760 4149 3519 2907 2384 2066)
        (BT.of8 2075 2412 2954 3586 4241 4879 5475 6012) (BT.of8 6478 6863 7161 7369 7486 7511 7449 7303)⟩))))
    (BT.node
      (BT.leaf (⟨4, 6, 25, 8855153156, 2228242881, 5184982867,
      BT.of8T
        (BT.of8 7471 7181 6823 6407 5943 5444 4925 4397) (BT.of8 3877 3381 2926 2532 2219 2007 1904 1904)
        (BT.of8 1988 2130 2313 2525 2761 3023 3309 3619) (BT.of8 3952 4303 4665 5029 5386 5724 6033 6302)
        (BT.of8 6519 6677 6765 6779 6712 6562 6326 6007) (BT.of8 5608 5135 4598 4013 3402 2805 2291 1983)
        (BT.of8 2010 2372 2939 3597 4280 4948 5576 6148) (BT.of8 6649 7071 7406 7649 7798 7852 7813 7684)⟩))
      (BT.node
        (BT.leaf (⟨4, 6, 24, 8857400976, 445658865, 5106767206,
      BT.of8T
        (BT.of8 7303 7013 6655 6238 5775 5278 4759 4234) (BT.of8 3718 3228 2784 2407 2121 1945 1886 1931)
        (BT.of8 2053 2227 2433 2662 2911 3181 3473 3787) (BT.of8 4122 4473 4835 5198 5554 5892 6200 6468)
        (BT.of8 6685 6842 6931 6945 6879 6729 6494 6176) (BT.of8 5778 5305 4768 4182 3567 2960 2423 2065)
        (BT.of8 2019 2315 2841 3475 4143 4802 5425 5992) (BT.of8 6490 6909 7242 7484 7632 7685 7645 7516)⟩))
        (BT.leaf (⟨3, 2, 13, 8732848838, 4333842151, 5855802458,
      BT.of8T
        (BT.of8 8019 7748 7396 6973 6488 5953 5380 4784) (BT.of8 4178 3579 3006 2484 2045 1732 1588 1621)
        (BT.of8 1787 2026 2295 2569 2840 3106 3369 3633) (BT.of8 3901 4176 4457 4740 5023 5296 5551 5780)
        (BT.of8 5972 6117 6206 6232 6187 6067 5868 5590) (BT.of8 5233 4802 4304 3751 3162 2573 2053 1733)
        (BT.of8 1778 2184 2799 3502 4228 4942 5620 6244) (BT.of8 6801 7281 7674 7975 8180 8285 8292 8202)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨4, 5, 25, 8764229372, 1924328076, 5400661454,
      BT.of8T
        (BT.of8 7684 7404 7048 6624 6144 5620 5064 4490) (BT.of8 3915 3355 2833 2373 2011 1784 1716 1793)
        (BT.of8 1971 2202 2456 2718 2981 3246 3515 3791) (BT.of8 4077 4373 4677 4985 5291 5585 5858 6100)
        (BT.of8 6301 6452 6543 6566 6516 6389 6180 5891) (BT.of8 5523 5081 4573 4012 3419 2826 2298 1946)
        (BT.of8 1917 2240 2793 3454 4148 4836 5489 6089) (BT.of8 6623 7079 7450 7728 7911 7997 7986 7880)⟩))
      (BT.node
        (BT.leaf (⟨4, 5, 24, 8838017790, 136318419, 5320317915,
      BT.of8T
        (BT.of8 7516 7236 6879 6456 5976 5452 4897 4325) (BT.of8 3752 3198 2684 2241 1908 1725 1711 1838)
        (BT.of8 2053 2311 2584 2859 3132 3404 3678 3958) (BT.of8 4246 4543 4848 5155 5460 5753 6025 6267)
        (BT.of8 6467 6617 6708 6732 6682 6555 6348 6059) (BT.of8 5692 5251 4743 4182 3586 2986 2439 2045)
        (BT.of8 1944 2196 2703 3338 4017 4694 5340 5936) (BT.of8 6466 6919 7288 7565 7746 7831 7819 7713)⟩))
        (BT.leaf (⟨4, 4, 25, 8699374821, 1615992747, 5732688267,
      BT.of8T
        (BT.of8 7880 7617 7271 6849 6362 5822 5239 4629) (BT.of8 4006 3388 2797 2263 1831 1563 1515 1666)
        (BT.of8 1935 2253 2578 2893 3190 3470 3735 3991) (BT.of8 4242 4492 4744 4996 5246 5489 5718 5925)
        (BT.of8 6100 6234 6318 6344 6304 6193 6007 5745) (BT.of8 5406 4994 4515 3980 3406 2821 2282 1892)
        (BT.of8 1805 2087 2625 3286 3990 4694 5369 5996) (BT.of8 6561 7051 7457 7771 7990 8110 8131 8053)⟩))))
    (BT.node
      (BT.leaf (⟨4, 4, 24, 8840774029, 188209679, 5646314521,
      BT.of8T
        (BT.of8 7713 7449 7102 6681 6194 5653 5071 4462) (BT.of8 3841 3227 2643 2123 1719 1503 1521 1728)
        (BT.of8 2034 2374 2714 3038 3343 3628 3898 4157) (BT.of8 4410 4662 4914 5166 5416 5658 5887 6092)
        (BT.of8 6267 6400 6484 6509 6469 6359 6174 5912) (BT.of8 5574 5163 4685 4150 3575 2985 2431 2005)
        (BT.of8 1850 2056 2544 3175 3863 4556 5223 5845) (BT.of8 6406 6893 7296 7609 7826 7945 7965 7886)⟩))
      (BT.node
        (BT.leaf (⟨2, 0, 7, 8395553080, 7326877963, 9780922421,
      BT.of8T
        (BT.of8 8807 8622 8338 7963 7503 6967 6365 5710) (BT.of8 5012 4285 3542 2799 2073 1394 843 694)
        (BT.of8 1049 1545 2038 2493 2902 3261 3573 3840) (BT.of8 4070 4267 4440 4594 4734 4863 4981 5087)
        (BT.of8 5177 5246 5285 5288 5245 5150 4996 4777) (BT.of8 4490 4132 3705 3212 2659 2061 1452 950)
        (BT.of8 915 1440 2168 2955 3754 4541 5299 6012) (BT.of8 6669 7257 7767 8189 8517 8745 8870 8891)⟩))
        (BT.leaf (⟨3, 1, 13, 8517951187, 3709233717, 6859600340,
      BT.of8T
        (BT.of8 8360 8135 7818 7415 6935 6388 5785 5138) (BT.of8 4461 3769 3080 2417 1816 1349 1149 1290)
        (BT.of8 1641 2058 2474 2865 3219 3536 3816 4065) (BT.of8 4288 4492 4681 4861 5033 5198 5354 5497)
        (BT.of8 5618 5713 5771 5784 5745 5647 5484 5251) (BT.of8 4948 4574 4134 3632 3084 2512 1965 1554)
        (BT.of8 1473 1807 2402 3109 3853 4595 5312 5984) (BT.of8 6598 7142 7605 7978 8257 8436 8512 8487)⟩)))))

private theorem check_cells_12_4 : cells_12_4.all (checkCell 64 7 2 29 200 intTree_12) = true := by decide

def cells_12_5 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 1, 12, 8806183721, 210574703, 6405968560,
      BT.of8T
        (BT.of8 8047 7820 7501 7097 6616 6068 5465 4820) (BT.of8 4145 3459 2780 2137 1583 1225 1205 1491)
        (BT.of8 1911 2359 2791 3191 3551 3871 4154 4404) (BT.of8 4627 4830 5018 5195 5364 5526 5677 5815)
        (BT.of8 5933 6024 6079 6090 6050 5952 5789 5559) (BT.of8 5259 4889 4454 3959 3417 2850 2298 1846)
        (BT.of8 1643 1819 2304 2947 3652 4369 5067 5726) (BT.of8 6329 6864 7319 7687 7960 8134 8207 8177)⟩))
      (BT.node
        (BT.leaf (⟨3, 0, 13, 8752875871, 3030276381, 8600215744,
      BT.of8T
        (BT.of8 8580 8420 8159 7802 7357 6830 6233 5574) (BT.of8 4868 4126 3364 2597 1851 1173 743 916)
        (BT.of8 1439 2013 2562 3064 3511 3901 4232 4508) (BT.of8 4733 4913 5054 5163 5247 5312 5362 5398)
        (BT.of8 5421 5429 5417 5379 5309 5199 5042 4833) (BT.of8 4566 4238 3848 3399 2897 2356 1805 1323)
        (BT.of8 1114 1379 1960 2667 3417 4173 4912 5618) (BT.of8 6274 6870 7392 7833 8183 8436 8588 8636)⟩))
        (BT.leaf (⟨3, 0, 12, 9211609328, 601114028, 7920763163,
      BT.of8T
        (BT.of8 8274 8110 7846 7487 7040 6511 5912 5253) (BT.of8 4547 3806 3047 2288 1562 956 772 1170)
        (BT.of8 1750 2339 2894 3399 3848 4239 4571 4847) (BT.of8 5073 5252 5393 5501 5583 5646 5692 5725)
        (BT.of8 5744 5748 5732 5690 5617 5504 5346 5136) (BT.of8 4870 4544 4158 3715 3220 2686 2142 1646)
        (BT.of8 1342 1425 1877 2514 3225 3956 4678 5370) (BT.of8 6016 6603 7118 7551 7895 8143 8290 8334)⟩))))
    (BT.node
      (BT.leaf (⟨4, 7, 23, 8924637489, 1052663056, 5003128149,
      BT.of8T
        (BT.of8 6910 6618 6267 5867 5430 4969 4497 4028) (BT.of8 3576 3155 2781 2468 2229 2071 1995 1996)
        (BT.of8 2063 2185 2354 2567 2822 3118 3452 3820) (BT.of8 4214 4626 5046 5462 5863 6236 6571 6855)
        (BT.of8 7080 7235 7315 7312 7223 7046 6780 6429) (BT.of8 5997 5492 4924 4308 3669 3041 2487 2112)
        (BT.of8 2047 2322 2827 3441 4086 4718 5310 5845) (BT.of8 6309 6693 6991 7199 7315 7341 7278 7133)⟩))
      (BT.node
        (BT.leaf (⟨4, 7, 22, 9073957487, 2854283636, 5087020528,
      BT.of8T
        (BT.of8 6744 6452 6101 5701 5263 4801 4328 3858) (BT.of8 3406 2987 2619 2317 2097 1967 1927 1967)
        (BT.of8 2072 2228 2427 2664 2939 3250 3595 3971) (BT.of8 4371 4788 5210 5628 6030 6404 6739 7024)
        (BT.of8 7248 7404 7483 7480 7390 7212 6945 6593) (BT.of8 6158 5649 5077 4454 3803 3157 2570 2139)
        (BT.of8 2000 2213 2685 3282 3920 4549 5140 5674) (BT.of8 6139 6523 6822 7031 7148 7174 7112 6967)⟩))
        (BT.leaf (⟨4, 6, 23, 8966863334, 1366144543, 5111671209,
      BT.of8T
        (BT.of8 7133 6843 6484 6068 5605 5107 4589 4065) (BT.of8 3550 3065 2628 2266 2005 1866 1851 1940)
        (BT.of8 2100 2304 2534 2782 3046 3327 3628 3948) (BT.of8 4287 4641 5004 5368 5724 6062 6370 6638)
        (BT.of8 6855 7012 7102 7116 7049 6899 6665 6346) (BT.of8 5947 5473 4934 4344 3722 3101 2537 2129)
        (BT.of8 2009 2238 2723 3335 3991 4643 5261 5825) (BT.of8 6322 6740 7073 7314 7461 7514 7475 7346)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨4, 6, 22, 9198925417, 3194986131, 5201410043,
      BT.of8T
        (BT.of8 6967 6677 6319 5902 5438 4940 4420 3895) (BT.of8 3380 2895 2463 2112 1873 1769 1798 1930)
        (BT.of8 2127 2361 2615 2883 3163 3457 3767 4095) (BT.of8 4440 4799 5166 5532 5890 6229 6538 6806)
        (BT.of8 7024 7181 7270 7284 7217 7066 6831 6511) (BT.of8 6110 5633 5090 4494 3862 3226 2633 2173)
        (BT.of8 1980 2142 2588 3181 3828 4475 5092 5655) (BT.of8 6152 6570 6903 7145 7293 7347 7308 7180)⟩))
      (BT.node
        (BT.leaf (⟨3, 3, 10, 9648827203, 5729787221, 5425296145,
      BT.of8T
        (BT.of8 6632 6340 5984 5573 5118 4634 4132 3627) (BT.of8 3138 2681 2281 1965 1762 1690 1741 1887)
        (BT.of8 2093 2335 2600 2884 3187 3510 3855 4220) (BT.of8 4604 5000 5402 5800 6185 6545 6870 7149)
        (BT.of8 7371 7529 7613 7618 7539 7373 7119 6779) (BT.of8 6356 5857 5289 4667 4007 3337 2699 2175)
        (BT.of8 1901 1995 2406 2984 3623 4262 4869 5421) (BT.of8 5906 6311 6630 6858 6993 7035 6986 6849)⟩))
        (BT.leaf (⟨3, 2, 11, 9220688335, 2812042552, 5517188742,
      BT.of8T
        (BT.of8 7362 7090 6738 6314 5830 5296 4725 4133) (BT.of8 3536 2952 2409 1946 1620 1497 1590 1833)
        (BT.of8 2148 2483 2816 3135 3438 3728 4009 4285) (BT.of8 4561 4840 5122 5405 5684 5954 6205 6431)
        (BT.of8 6619 6762 6851 6876 6833 6715 6519 6244) (BT.of8 5891 5464 4968 4415 3821 3210 2627 2153)
        (BT.of8 1919 2037 2461 3056 3718 4391 5042 5646) (BT.of8 6189 6658 7042 7337 7536 7637 7641 7548)⟩))))
    (BT.node
      (BT.leaf (⟨3, 2, 10, 10273656534, 6667258209, 5927650511,
      BT.of8T
        (BT.of8 7053 6783 6432 6009 5524 4988 4415 3818) (BT.of8 3214 2622 2072 1612 1323 1292 1500 1836)
        (BT.of8 2214 2595 2961 3307 3633 3944 4242 4535) (BT.of8 4825 5116 5408 5700 5986 6261 6518 6746)
        (BT.of8 6937 7081 7170 7196 7152 7032 6834 6556) (BT.of8 6199 5765 5262 4697 4084 3445 2813 2253)
        (BT.of8 1882 1852 2183 2737 3384 4053 4703 5309) (BT.of8 5855 6326 6715 7012 7215 7319 7326 7236)⟩))
      (BT.node
        (BT.leaf (⟨3, 3, 9, 10784186631, 9204246471, 6183778793,
      BT.of8T
        (BT.of8 6413 6122 5765 5352 4893 4401 3888 3370) (BT.of8 2862 2384 1961 1629 1431 1401 1521 1740)
        (BT.of8 2013 2311 2624 2950 3289 3643 4014 4402) (BT.of8 4804 5216 5630 6037 6429 6795 7124 7404)
        (BT.of8 7628 7785 7868 7870 7787 7617 7357 7009) (BT.of8 6577 6066 5484 4842 4155 3446 2748 2128)
        (BT.of8 1719 1698 2070 2651 3304 3958 4578 5143) (BT.of8 5638 6053 6380 6616 6757 6805 6761 6628)⟩))
        (BT.leaf (⟨3, 3, 8, 12432996201, 12243259960, 7473701686,
      BT.of8T
        (BT.of8 6324 6036 5679 5264 4800 4300 3776 3241) (BT.of8 2709 2197 1729 1341 1100 1074 1246 1529)
        (BT.of8 1858 2205 2560 2922 3293 3677 4073 4484) (BT.of8 4905 5333 5760 6178 6578 6950 7283 7566)
        (BT.of8 7790 7947 8028 8027 7939 7763 7496 7139) (BT.of8 6697 6173 5575 4914 4201 3456 2706 2004)
        (BT.of8 1476 1368 1752 2375 3065 3748 4390 4974) (BT.of8 5484 5912 6251 6496 6647 6702 6663 6536)⟩)))))

private theorem check_cells_12_5 : cells_12_5.all (checkCell 64 7 2 29 200 intTree_12) = true := by decide

def cells_12_6 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 2, 9, 12144537287, 10631493018, 6833766978,
      BT.of8T
        (BT.of8 6828 6561 6213 5792 5307 4770 4192 3587) (BT.of8 2970 2359 1781 1287 993 1039 1355 1769)
        (BT.of8 2200 2619 3015 3386 3735 4066 4384 4695) (BT.of8 5002 5309 5615 5918 6215 6499 6762 6995)
        (BT.of8 7190 7337 7427 7453 7407 7285 7084 6800) (BT.of8 6436 5994 5478 4898 4263 3593 2912 2272)
        (BT.of8 1775 1603 1859 2400 3055 3736 4398 5016) (BT.of8 5572 6053 6450 6756 6966 7078 7090 7006)⟩))
      (BT.node
        (BT.leaf (⟨3, 2, 8, 15115935408, 14612020861, 8451363994,
      BT.of8T
        (BT.of8 6731 6470 6126 5708 5225 4687 4106 3494) (BT.of8 2864 2231 1614 1052 671 750 1159 1635)
        (BT.of8 2106 2554 2974 3366 3735 4085 4422 4751) (BT.of8 5076 5399 5720 6037 6345 6639 6910 7150)
        (BT.of8 7349 7499 7590 7616 7569 7444 7238 6948) (BT.of8 6576 6124 5596 4999 4343 3643 2919 2210)
        (BT.of8 1602 1304 1526 2098 2789 3499 4185 4822) (BT.of8 5394 5889 6299 6616 6836 6957 6979 6902)⟩))
        (BT.leaf (⟨3, 1, 11, 9573415890, 3668785753, 6426643223,
      BT.of8T
        (BT.of8 7708 7481 7162 6758 6277 5729 5126 4481) (BT.of8 3806 3120 2444 1812 1297 1059 1225 1637)
        (BT.of8 2119 2599 3052 3465 3836 4165 4456 4713) (BT.of8 4943 5152 5345 5526 5698 5862 6015 6154)
        (BT.of8 6272 6363 6418 6429 6389 6291 6128 5898) (BT.of8 5598 5228 4792 4295 3748 3170 2593 2080)
        (BT.of8 1752 1763 2126 2704 3374 4071 4756 5407) (BT.of8 6004 6534 6987 7352 7623 7796 7868 7838)⟩))))
    (BT.node
      (BT.leaf (⟨3, 1, 10, 11175465474, 7927450312, 6960380695,
      BT.of8T
        (BT.of8 7394 7169 6853 6451 5971 5425 4822 4175) (BT.of8 3497 2805 2120 1477 974 862 1208 1720)
        (BT.of8 2252 2762 3233 3662 4045 4386 4688 4956) (BT.of8 5196 5415 5617 5807 5988 6159 6318 6462)
        (BT.of8 6585 6678 6736 6748 6709 6611 6448 6216) (BT.of8 5914 5540 5098 4593 4034 3436 2823 2244)
        (BT.of8 1795 1640 1879 2399 3047 3735 4418 5068) (BT.of8 5667 6199 6654 7022 7296 7472 7547 7521)⟩))
      (BT.node
        (BT.leaf (⟨3, 0, 11, 10304942882, 4795575764, 7915535795,
      BT.of8T
        (BT.of8 7935 7771 7507 7148 6700 6172 5574 4915) (BT.of8 4209 3468 2709 1952 1236 711 821 1383)
        (BT.of8 2010 2618 3183 3694 4148 4542 4878 5158) (BT.of8 5387 5571 5715 5827 5912 5978 6027 6062)
        (BT.of8 6082 6087 6071 6030 5956 5843 5685 5475) (BT.of8 5208 4883 4497 4053 3557 3019 2462 1928)
        (BT.of8 1521 1422 1724 2284 2956 3666 4374 5057) (BT.of8 5697 6278 6789 7220 7562 7808 7954 7996)⟩))
        (BT.leaf (⟨3, 0, 10, 12798327546, 9826408148, 8765525084,
      BT.of8T
        (BT.of8 7615 7454 7193 6837 6392 5866 5270 4612) (BT.of8 3906 3165 2402 1637 909 463 881 1544)
        (BT.of8 2204 2827 3400 3918 4377 4776 5117 5403) (BT.of8 5637 5827 5978 6097 6190 6262 6318 6359)
        (BT.of8 6385 6395 6383 6345 6274 6163 6006 5796) (BT.of8 5529 5202 4813 4365 3861 3310 2729 2150)
        (BT.of8 1643 1369 1507 1991 2634 3333 4037 4718) (BT.of8 5358 5940 6453 6886 7230 7479 7627 7673)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 1, 9, 14141178814, 12714014711, 8199114737,
      BT.of8T
        (BT.of8 7158 6939 6628 6230 5755 5211 4609 3961) (BT.of8 3279 2578 1874 1198 648 649 1155 1738)
        (BT.of8 2305 2836 3323 3764 4160 4512 4826 5106) (BT.of8 5358 5589 5804 6006 6198 6379 6548 6700)
        (BT.of8 6829 6928 6989 7005 6967 6869 6705 6471) (BT.of8 6165 5785 5335 4819 4243 3621 2972 2330)
        (BT.of8 1770 1457 1578 2063 2711 3409 4102 4763) (BT.of8 5371 5913 6376 6752 7034 7217 7299 7279)⟩))
      (BT.node
        (BT.leaf (⟨3, 1, 8, 18515520423, 17738854816, 10261132753,
      BT.of8T
        (BT.of8 7046 6835 6531 6141 5671 5132 4534 3888) (BT.of8 3206 2500 1784 1073 419 453 1069 1689)
        (BT.of8 2275 2818 3315 3766 4171 4533 4857 5149) (BT.of8 5414 5658 5886 6101 6305 6499 6678 6839)
        (BT.of8 6977 7083 7149 7168 7132 7035 6870 6633) (BT.of8 6322 5936 5477 4949 4357 3712 3029 2332)
        (BT.of8 1679 1220 1247 1744 2426 3153 3869 4549) (BT.of8 5173 5728 6204 6592 6884 7078 7169 7158)⟩))
        (BT.leaf (⟨3, 0, 9, 16880993932, 15561931439, 10526969067,
      BT.of8T
        (BT.of8 7366 7212 6957 6607 6168 5648 5056 4403) (BT.of8 3700 2960 2195 1421 664 293 941 1647)
        (BT.of8 2322 2951 3529 4050 4513 4916 5262 5553) (BT.of8 5795 5992 6151 6279 6382 6464 6529 6580)
        (BT.of8 6615 6632 6628 6595 6529 6421 6266 6057) (BT.of8 5789 5459 5066 4611 4097 3530 2923 2298)
        (BT.of8 1704 1268 1238 1660 2297 3002 3715 4405) (BT.of8 5053 5643 6163 6603 6955 7210 7366 7418)⟩))))
    (BT.node
      (BT.leaf (⟨3, 0, 8, 15854326057, 16542642288, 10124832170,
      BT.of8T
        (BT.of8 7237 7091 6846 6505 6074 5563 4979 4334) (BT.of8 3640 2908 2152 1389 656 372 993 1688)
        (BT.of8 2357 2983 3559 4080 4544 4950 5300 5596) (BT.of8 5844 6049 6217 6355 6468 6561 6638 6700)
        (BT.of8 6745 6772 6776 6751 6690 6587 6435 6227) (BT.of8 5959 5627 5230 4767 4242 3660 3029 2366)
        (BT.of8 1700 1124 930 1333 2002 2734 3468 4176) (BT.of8 4838 5442 5974 6425 6786 7052 7217 7279)⟩))
      (BT.node
        (BT.leaf (⟨2, 1, 3, 18040587166, 16951077358, 11507774804,
      BT.of8T
        (BT.of8 6674 6404 6055 5638 5161 4636 4073 3484) (BT.of8 2881 2273 1675 1103 603 427 765 1219)
        (BT.of8 1672 2109 2528 2932 3326 3716 4105 4497) (BT.of8 4891 5287 5681 6068 6440 6788 7103 7375)
        (BT.of8 7595 7754 7843 7856 7787 7632 7388 7056) (BT.of8 6636 6133 5551 4898 4184 3422 2630 1838)
        (BT.of8 1133 858 1319 2052 2823 3573 4276 4916) (BT.of8 5482 5965 6358 6655 6854 6953 6955 6860)⟩))
        (BT.leaf (⟨2, 1, 2, 18910139724, 13063735287, 18035710194,
      BT.of8T
        (BT.of8 7244 6979 6635 6221 5748 5224 4662 4072) (BT.of8 3464 2850 2238 1639 1058 511 177 588)
        (BT.of8 1061 1516 1954 2379 2794 3205 3617 4030) (BT.of8 4445 4861 5274 5676 6060 6419 6742 7020)
        (BT.of8 7243 7402 7490 7499 7425 7263 7011 6668) (BT.of8 6237 5720 5123 4453 3719 2931 2104 1262)
        (BT.of8 509 722 1540 2389 3216 4000 4728 5388) (BT.of8 5971 6469 6874 7182 7392 7501 7510 7423)⟩)))))

private theorem check_cells_12_6 : cells_12_6.all (checkCell 64 7 2 29 200 intTree_12) = true := by decide

def cells_12_7 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 1, 7, 18675209953, 18361407852, 11183886891,
      BT.of8T
        (BT.of8 7081 6879 6584 6201 5739 5207 4615 3975) (BT.of8 3298 2597 1884 1174 502 360 958 1577)
        (BT.of8 2164 2709 3210 3665 4077 4447 4780 5082) (BT.of8 5358 5614 5854 6082 6299 6504 6695 6866)
        (BT.of8 7012 7125 7197 7220 7187 7090 6924 6685) (BT.of8 6369 5978 5511 4972 4366 3702 2991 2252)
        (BT.of8 1524 941 931 1516 2261 3027 3772 4472) (BT.of8 5114 5685 6174 6574 6879 7083 7185 7184)⟩))
      (BT.node
        (BT.leaf (⟨3, 1, 6, 15730430470, 15149295146, 11072736983,
      BT.of8T
        (BT.of8 7255 7062 6774 6398 5944 5418 4834 4200) (BT.of8 3531 2838 2135 1442 799 451 831 1405)
        (BT.of8 1976 2515 3015 3471 3885 4260 4600 4910) (BT.of8 5196 5462 5713 5952 6180 6396 6597 6777)
        (BT.of8 6931 7051 7128 7155 7124 7028 6862 6621) (BT.of8 6302 5906 5432 4885 4269 3591 2861 2093)
        (BT.of8 1314 638 731 1461 2268 3068 3835 4553) (BT.of8 5209 5792 6293 6704 7018 7232 7343 7350)⟩))
        (BT.leaf (⟨3, 0, 7, 13696306226, 15247629892, 9519629702,
      BT.of8T
        (BT.of8 7252 7117 6882 6551 6131 5629 5057 4423) (BT.of8 3741 3023 2287 1557 893 604 1031 1665)
        (BT.of8 2309 2921 3489 4006 4468 4874 5226 5526) (BT.of8 5780 5992 6168 6316 6440 6544 6632 6705)
        (BT.of8 6762 6799 6812 6796 6742 6644 6495 6289) (BT.of8 6021 5688 5287 4819 4285 3691 3042 2349)
        (BT.of8 1632 947 609 1084 1822 2594 3355 4082) (BT.of8 4761 5378 5923 6386 6759 7036 7212 7284)⟩))))
    (BT.node
      (BT.leaf (⟨3, 0, 6, 14556746290, 14579814150, 10431994959,
      BT.of8T
        (BT.of8 7410 7284 7058 6736 6325 5833 5270 4647) (BT.of8 3977 3274 2556 1851 1219 854 1051 1580)
        (BT.of8 2179 2768 3324 3833 4291 4695 5048 5351) (BT.of8 5609 5826 6010 6166 6299 6414 6513 6596)
        (BT.of8 6664 6711 6733 6724 6677 6584 6440 6236) (BT.of8 5969 5636 5233 4761 4222 3620 2960 2250)
        (BT.of8 1503 749 354 1021 1822 2625 3405 4147) (BT.of8 4838 5467 6023 6496 6879 7165 7351 7433)⟩))
      (BT.node
        (BT.leaf (⟨3, 1, 5, 14378663707, 11782325447, 12024180005,
      BT.of8T
        (BT.of8 7535 7346 7063 6692 6242 5721 5141 4512) (BT.of8 3847 3158 2461 1774 1129 646 704 1180)
        (BT.of8 1722 2249 2743 3198 3614 3991 4335 4651) (BT.of8 4943 5217 5476 5724 5961 6185 6394 6582)
        (BT.of8 6743 6868 6950 6980 6951 6856 6690 6447) (BT.of8 6127 5727 5250 4697 4074 3388 2647 1863)
        (BT.of8 1056 352 777 1606 2445 3262 4042 4770) (BT.of8 5436 6027 6535 6953 7274 7494 7611 7624)⟩))
        (BT.leaf (⟨3, 1, 4, 13609281494, 7892352946, 13122542241,
      BT.of8T
        (BT.of8 7868 7681 7399 7029 6580 6060 5480 4851) (BT.of8 4185 3496 2796 2102 1437 859 603 912)
        (BT.of8 1416 1931 2420 2874 3289 3667 4013 4331) (BT.of8 4627 4905 5169 5422 5664 5895 6109 6302)
        (BT.of8 6467 6597 6682 6714 6687 6593 6427 6184) (BT.of8 5862 5461 4981 4425 3799 3109 2364 1575)
        (BT.of8 765 283 1033 1887 2736 3560 4345 5077) (BT.of8 5746 6342 6853 7274 7598 7821 7940 7955)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 0, 5, 13374737301, 10945705192, 10373779288,
      BT.of8T
        (BT.of8 7678 7558 7338 7022 6617 6131 5574 4958) (BT.of8 4294 3598 2887 2188 1546 1086 1050 1435)
        (BT.of8 1973 2535 3075 3575 4028 4431 4783 5088) (BT.of8 5348 5570 5759 5921 6062 6185 6292 6385)
        (BT.of8 6460 6516 6546 6544 6503 6416 6275 6074) (BT.of8 5809 5476 5073 4600 4058 3453 2788 2073)
        (BT.of8 1318 555 407 1182 2003 2816 3604 4354) (BT.of8 5053 5688 6251 6731 7121 7414 7606 7694)⟩))
      (BT.node
        (BT.leaf (⟨3, 0, 4, 11506508985, 6143096262, 10160094411,
      BT.of8T
        (BT.of8 8006 7889 7671 7357 6953 6469 5913 5297) (BT.of8 4632 3935 3220 2509 1837 1281 1029 1236)
        (BT.of8 1704 2238 2765 3259 3708 4109 4461 4766) (BT.of8 5027 5251 5443 5609 5754 5882 5995 6093)
        (BT.of8 6175 6237 6272 6276 6239 6156 6018 5820) (BT.of8 5557 5225 4822 4349 3808 3202 2538 1826)
        (BT.of8 1085 420 697 1479 2299 3113 3903 4656) (BT.of8 5357 5997 6562 7046 7438 7735 7929 8020)⟩))
        (BT.leaf (⟨2, 1, 1, 11078985919, 2530188769, 16445468847,
      BT.of8T
        (BT.of8 7888 7620 7274 6858 6382 5858 5295 4704) (BT.of8 4098 3486 2877 2281 1706 1159 654 288)
        (BT.of8 474 885 1306 1721 2132 2541 2952 3366) (BT.of8 3785 4204 4620 5026 5414 5775 6100 6379)
        (BT.of8 6603 6762 6850 6858 6782 6617 6363 6018) (BT.of8 5584 5064 4465 3793 3057 2269 1447 644)
        (BT.of8 522 1318 2187 3048 3879 4665 5393 6053) (BT.of8 6635 7131 7534 7840 8047 8153 8160 8070)⟩))))
    (BT.node
      (BT.leaf (⟨2, 1, 0, 10664667844, 10704052708, 10724281397,
      BT.of8T
        (BT.of8 8251 7976 7623 7203 6725 6200 5639 5055) (BT.of8 4457 3859 3270 2702 2165 1671 1243 922)
        (BT.of8 788 887 1135 1447 1786 2142 2512 2894) (BT.of8 3285 3683 4082 4475 4853 5207 5527 5803)
        (BT.of8 6025 6184 6273 6283 6211 6051 5803 5465) (BT.of8 5041 4532 3947 3294 2585 1843 1130 731)
        (BT.of8 1147 1917 2751 3586 4396 5164 5876 6521) (BT.of8 7089 7571 7961 8255 8450 8545 8541 8441)⟩))
      (BT.node
        (BT.leaf (⟨2, 0, 1, 10376353408, 222672912, 12175757056,
      BT.of8T
        (BT.of8 8442 8285 8029 7681 7247 6736 6159 5525) (BT.of8 4848 4140 3413 2683 1967 1294 751 660)
        (BT.of8 1071 1592 2103 2578 3009 3396 3740 4045) (BT.of8 4316 4561 4783 4988 5179 5357 5523 5673)
        (BT.of8 5802 5904 5971 5996 5970 5887 5740 5523) (BT.of8 5234 4868 4428 3913 3328 2679 1974 1226)
        (BT.of8 487 536 1330 2173 3015 3840 4631 5377) (BT.of8 6065 6684 7224 7676 8034 8292 8447 8497)⟩))
        (BT.leaf (⟨2, 0, 0, 10257804441, 6069120208, 17640344069,
      BT.of8T
        (BT.of8 8848 8678 8409 8047 7600 7075 6484 5836) (BT.of8 5144 4420 3676 2925 2177 1447 749 196)
        (BT.of8 617 1190 1724 2207 2638 3019 3353 3645) (BT.of8 3901 4127 4330 4515 4687 4847 4996 5131)
        (BT.of8 5246 5337 5396 5413 5383 5296 5146 4928) (BT.of8 4637 4273 3834 3322 2741 2097 1400 677)
        (BT.of8 342 1051 1876 2717 3554 4370 5153 5889) (BT.of8 6567 7176 7704 8145 8491 8737 8879 8916)⟩)))))

private theorem check_cells_12_7 : cells_12_7.all (checkCell 64 7 2 29 200 intTree_12) = true := by decide

def cells_12 : BT SpecCell := BT.of8T cells_12_0 cells_12_1 cells_12_2 cells_12_3 cells_12_4 cells_12_5 cells_12_6 cells_12_7

private theorem check_cells_12 : cells_12.all (checkCell 64 7 2 29 200 intTree_12) = true := by
  simp only [cells_12, BT.of8T, BT.all, check_cells_12_0, check_cells_12_1, check_cells_12_2,
    check_cells_12_3, check_cells_12_4, check_cells_12_5, check_cells_12_6, check_cells_12_7, Bool.and_self]

private theorem check_cover_12 : checkCover 4 cells_12 = true := by decide

def intTree_13 : BT CellIv7 :=
  BT.of8T
    (BT.of4
      (⟨⟨106531403195, 106531403220⟩, ⟨28469882567, 28469882595⟩, ⟨-7076991453, -7076991432⟩, ⟨29584970527, 29584970555⟩, ⟨-1442799582, -1442799561⟩, ⟨4185425692, 4185425696⟩, ⟨-832532934, -832532932⟩⟩)
      (⟨⟨89805407153, 89805407203⟩, ⟨19967924984, 19967925019⟩, ⟨-17890566827, -17890566792⟩, ⟨26780813234, 26780813283⟩, ⟨-3941321412, -3941321370⟩, ⟨3548232570, 3548232576⟩, ⟨-2370853212, -2370853206⟩⟩)
      (⟨⟨61991092307, 61991092332⟩, ⟨7630168553, 7630168581⟩, ⟨-20608741797, -20608741762⟩, ⟨21534080526, 21534080561⟩, ⟨-5343974216, -5343974174⟩, ⟨2370853206, 2370853210⟩, ⟨-3548232576, -3548232570⟩⟩)
      (⟨⟨32463573114, 32463573188⟩, ⟨-1932368284, -1932368249⟩, ⟨-15127058422, -15127058380⟩, ⟨14515398940, 14515398982⟩, ⟨-5127857301, -5127857266⟩, ⟨832532932, 832532934⟩, ⟨-4185425696, -4185425692⟩⟩))
    (BT.of4
      (⟨⟨11175418181, 11175418230⟩, ⟨-4012769341, -4012769306⟩, ⟨-5995607968, -5995607926⟩, ⟨6607267366, 6607267408⟩, ⟨-3047456244, -3047456209⟩, ⟨-832532934, -832532932⟩, ⟨-4185425696, -4185425692⟩⟩)
      (⟨⟨5302029432, 5302029482⟩, ⟨1468914048, 1468914076⟩, ⟨297807636, 297807671⟩, ⟨-1223146442, -1223146400⟩, ⟨817280289, 817280331⟩, ⟨-2370853212, -2370853206⟩, ⟨-3548232576, -3548232570⟩⟩)
      (⟨⟨16823095877, 16823095927⟩, ⟨9962590575, 9962590603⟩, ⟨-828097305, -828097263⟩, ⟨-8062149186, -8062149144⟩, ⟨6064013004, 6064013046⟩, ⟨-3548232576, -3548232570⟩, ⟨-2370853210, -2370853206⟩⟩)
      (⟨⟨41855317928, 41855317953⟩, ⟨15004967649, 15004967677⟩, ⟨-9330054874, -9330054853⟩, ⟨-13177924249, -13177924221⟩, ⟨12022115336, 12022115357⟩, ⟨-4185425696, -4185425692⟩, ⟨-832532934, -832532932⟩⟩))
    (BT.of4
      (⟨⟨71961315391, 71961315416⟩, ⟨12062836261, 12062836289⟩, ⟨-20541906371, -20541906350⟩, ⟨-16120055637, -16120055609⟩, ⟨17849845867, 17849845888⟩, ⟨-4185425696, -4185425692⟩, ⟨832532932, 832532934⟩⟩)
      (⟨⟨96993537417, 96993537467⟩, ⟨1249260894, 1249260922⟩, ⟨-27895901243, -27895901201⟩, ⟨-16775478867, -16775478825⟩, ⟨22659985460, 22659985509⟩, ⟨-3548232576, -3548232570⟩, ⟨2370853206, 2370853212⟩⟩)
      (⟨⟨108514603862, 108514603912⟩, ⟨-12680765573, -12680765545⟩, ⟨-26769996302, -26769996267⟩, ⟨-15372826056, -15372826021⟩, ⟨25654908300, 25654908342⟩, ⟨-2370853210, -2370853206⟩, ⟨3548232570, 3548232576⟩⟩)
      (⟨⟨102641215114, 102641215163⟩, ⟨-23055034646, -23055034597⟩, ⟨-17207459465, -17207459437⟩, ⟨-12434997925, -12434997897⟩, ⟨26250523600, 26250523649⟩, ⟨-832532934, -832532932⟩, ⟨4185425692, 4185425696⟩⟩))
    (BT.of4
      (⟨⟨81353060156, 81353060205⟩, ⟨-25135435689, -25135435640⟩, ⟨-3915206911, -3915206883⟩, ⟨-8687668451, -8687668423⟩, ⟨24170122557, 24170122606⟩, ⟨832532932, 832532934⟩, ⟨4185425692, 4185425696⟩⟩)
      (⟨⟨51825541012, 51825541037⟩, ⟨-18842020078, -18842020050⟩, ⟨6459062141, 6459062176⟩, ⟨-4938108105, -4938108063⟩, ⟨19493653795, 19493653837⟩, ⟨2370853206, 2370853212⟩, ⟨3548232570, 3548232576⟩⟩)
      (⟨⟨24011226141, 24011226191⟩, ⟨-8756073522, -8756073487⟩, ⟨9177237111, 9177237146⟩, ⟨-1943185272, -1943185223⟩, ⟨12654651051, 12654651086⟩, ⟨3548232570, 3548232576⟩, ⟨2370853206, 2370853210⟩⟩)
      (⟨⟨7285230124, 7285230149⟩, ⟨-1402078657, -1402078629⟩, ⟨4134860044, 4134860065⟩, ⟨-286990697, -286990669⟩, ⟨4384930949, 4384930970⟩, ⟨4185425692, 4185425696⟩, ⟨832532932, 832532934⟩⟩))
    (BT.of4
      (⟨⟨7285230124, 7285230149⟩, ⟨-1402078657, -1402078629⟩, ⟨-4134860065, -4134860044⟩, ⟨-286990697, -286990669⟩, ⟨-4384930970, -4384930949⟩, ⟨4185425692, 4185425696⟩, ⟨-832532934, -832532932⟩⟩)
      (⟨⟨24011226141, 24011226191⟩, ⟨-8756073522, -8756073487⟩, ⟨-9177237146, -9177237111⟩, ⟨-1943185272, -1943185223⟩, ⟨-12654651093, -12654651051⟩, ⟨3548232570, 3548232576⟩, ⟨-2370853212, -2370853206⟩⟩)
      (⟨⟨51825541012, 51825541037⟩, ⟨-18842020078, -18842020050⟩, ⟨-6459062176, -6459062141⟩, ⟨-4938108105, -4938108070⟩, ⟨-19493653837, -19493653795⟩, ⟨2370853206, 2370853210⟩, ⟨-3548232576, -3548232570⟩⟩)
      (⟨⟨81353060156, 81353060230⟩, ⟨-25135435689, -25135435654⟩, ⟨3915206883, 3915206925⟩, ⟨-8687668451, -8687668409⟩, ⟨-24170122592, -24170122557⟩, ⟨832532932, 832532934⟩, ⟨-4185425696, -4185425692⟩⟩))
    (BT.of4
      (⟨⟨102641215114, 102641215163⟩, ⟨-23055034632, -23055034597⟩, ⟨17207459423, 17207459465⟩, ⟨-12434997939, -12434997897⟩, ⟨-26250523649, -26250523614⟩, ⟨-832532934, -832532932⟩, ⟨-4185425696, -4185425692⟩⟩)
      (⟨⟨108514603862, 108514603912⟩, ⟨-12680765573, -12680765545⟩, ⟨26769996267, 26769996302⟩, ⟨-15372826063, -15372826021⟩, ⟨-25654908342, -25654908300⟩, ⟨-2370853212, -2370853206⟩, ⟨-3548232576, -3548232570⟩⟩)
      (⟨⟨96993537417, 96993537467⟩, ⟨1249260894, 1249260922⟩, ⟨27895901201, 27895901243⟩, ⟨-16775478867, -16775478825⟩, ⟨-22659985502, -22659985460⟩, ⟨-3548232576, -3548232570⟩, ⟨-2370853210, -2370853206⟩⟩)
      (⟨⟨71961315391, 71961315416⟩, ⟨12062836261, 12062836289⟩, ⟨20541906350, 20541906371⟩, ⟨-16120055637, -16120055609⟩, ⟨-17849845888, -17849845867⟩, ⟨-4185425696, -4185425692⟩, ⟨-832532934, -832532932⟩⟩))
    (BT.of4
      (⟨⟨41855317928, 41855317953⟩, ⟨15004967649, 15004967677⟩, ⟨9330054853, 9330054874⟩, ⟨-13177924249, -13177924221⟩, ⟨-12022115357, -12022115336⟩, ⟨-4185425696, -4185425692⟩, ⟨832532932, 832532934⟩⟩)
      (⟨⟨16823095877, 16823095927⟩, ⟨9962590575, 9962590603⟩, ⟨828097263, 828097305⟩, ⟨-8062149186, -8062149144⟩, ⟨-6064013046, -6064012997⟩, ⟨-3548232576, -3548232570⟩, ⟨2370853206, 2370853212⟩⟩)
      (⟨⟨5302029432, 5302029482⟩, ⟨1468914048, 1468914076⟩, ⟨-297807671, -297807636⟩, ⟨-1223146435, -1223146400⟩, ⟨-817280331, -817280289⟩, ⟨-2370853210, -2370853206⟩, ⟨3548232570, 3548232576⟩⟩)
      (⟨⟨11175418181, 11175418230⟩, ⟨-4012769341, -4012769292⟩, ⟨5995607940, 5995607968⟩, ⟨6607267366, 6607267394⟩, ⟨3047456209, 3047456258⟩, ⟨-832532934, -832532932⟩, ⟨4185425692, 4185425696⟩⟩))
    (BT.of4
      (⟨⟨32463573139, 32463573188⟩, ⟨-1932368298, -1932368249⟩, ⟨15127058380, 15127058408⟩, ⟨14515398954, 14515398982⟩, ⟨5127857252, 5127857301⟩, ⟨832532932, 832532934⟩, ⟨4185425692, 4185425696⟩⟩)
      (⟨⟨61991092307, 61991092332⟩, ⟨7630168553, 7630168581⟩, ⟨20608741762, 20608741797⟩, ⟨21534080526, 21534080568⟩, ⟨5343974174, 5343974216⟩, ⟨2370853206, 2370853212⟩, ⟨3548232570, 3548232576⟩⟩)
      (⟨⟨89805407153, 89805407203⟩, ⟨19967924984, 19967925019⟩, ⟨17890566792, 17890566827⟩, ⟨26780813234, 26780813283⟩, ⟨3941321370, 3941321405⟩, ⟨3548232570, 3548232576⟩, ⟨2370853206, 2370853210⟩⟩)
      (⟨⟨106531403195, 106531403220⟩, ⟨28469882567, 28469882595⟩, ⟨7076991432, 7076991453⟩, ⟨29584970527, 29584970555⟩, ⟨1442799561, 1442799582⟩, ⟨4185425692, 4185425696⟩, ⟨832532932, 832532934⟩⟩))

private theorem check_intTree_13 : intTree_13 = buildIntTree 1 3 7 2 1 1 32 5 0 := by decide

def cells_13 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.node
        (BT.leaf (⟨1, 1, 3, 7546557702, 8860175352, 1012300515,
      BT.of4T
        (BT.of8 6795 6150 5226 4105 2849 1586 1132 2265) (BT.of8 3679 4923 5787 6113 5802 4829 3260 1315)
        (BT.of8 1376 3594 5648 7222 8123 8247 7585 6231) (BT.of8 4381 2413 1690 3172 4841 6113 6856 7063)⟩))
        (BT.leaf (⟨1, 1, 2, 5351452164, 5610067047, 1428149865,
      BT.of4T
        (BT.of8 5387 4789 3986 3103 2308 1967 2458 3499) (BT.of8 4671 5703 6392 6574 6150 5101 3529 1865)
        (BT.of8 2102 4117 6157 7760 8703 8870 8248 6919) (BT.of8 5053 2894 952 1836 3510 4758 5469 5653)⟩)))
      (BT.node
        (BT.leaf (⟨1, 1, 1, 7652980567, 7241783110, 2197210259,
      BT.of4T
        (BT.of8 5444 4571 3438 2166 992 1285 2698 4222) (BT.of8 5658 6849 7635 7879 7488 6451 4852 2950)
        (BT.of8 1758 3028 4952 6537 7491 7683 7096 5812) (BT.of8 4007 1957 958 2634 4246 5377 5939 5937)⟩))
        (BT.leaf (⟨2, 3, 1, 8965600471, 9643906072, 3804373698,
      BT.of4T
        (BT.of8 6353 5658 4669 3418 1944 609 1862 3716) (BT.of8 5464 6894 7821 8104 7668 6523 4773 2637)
        (BT.of8 966 2533 4491 5958 6732 6733 5980 4587) (BT.of8 2750 868 1693 3527 5038 6086 6632 6701)⟩))))
    (BT.node
      (BT.node
        (BT.leaf (⟨2, 3, 0, 9080936165, 9013115173, 2263150865,
      BT.of4T
        (BT.of8 6850 6238 5317 4115 2657 1059 1183 2992) (BT.of8 4749 6199 7150 7458 7048 5927 4197 2070)
        (BT.of8 838 2876 4852 6301 7046 7013 6224 4793) (BT.of8 2922 1047 1750 3611 5187 6314 6946 7106)⟩))
        (BT.leaf (⟨2, 2, 1, 7184302999, 7768054263, 3714387653,
      BT.of4T
        (BT.of8 6873 5833 4449 2869 1246 721 2219 3738) (BT.of8 5121 6270 7068 7395 7154 6303 4872 2985)
        (BT.of8 1015 1841 3880 5567 6644 6970 6501 5291) (BT.of8 3494 1408 1377 3477 5331 6668 7374 7425)⟩)))
      (BT.node
        (BT.leaf (⟨2, 2, 0, 7800589838, 7318843021, 4226862896,
      BT.of4T
        (BT.of8 7319 6347 5030 3512 1921 550 1487 2981) (BT.of8 4377 5556 6394 6766 6572 5768 4383 2543)
        (BT.of8 756 2144 4179 5835 6880 7174 6677 5449) (BT.of8 3661 1723 1749 3719 5575 6946 7700 7807)⟩))
        (BT.leaf (⟨1, 0, 3, 6484267156, 6450144455, 1679445548,
      BT.of4T
        (BT.of8 8154 7177 5638 3744 1772 852 2255 3560) (BT.of8 4463 4951 5068 4873 4410 3696 2760 1772)
        (BT.of8 1591 2775 4352 5835 6962 7543 7456 6665) (BT.of8 5245 3440 2091 2996 4950 6719 7932 8424)⟩)))))
  (BT.node
    (BT.node
      (BT.node
        (BT.leaf (⟨2, 1, 5, 6411226999, 5528491254, 2388785281,
      BT.of4T
        (BT.of8 6711 5740 4326 2738 1559 1957 3120 4156) (BT.of8 4895 5318 5437 5253 4741 3866 2611 1066)
        (BT.of8 1163 3132 5115 6830 8061 8641 8472 7550) (BT.of8 5971 3958 2068 2229 4012 5644 6705 7063)⟩))
        (BT.leaf (⟨2, 1, 4, 7292643085, 7649037536, 2178029404,
      BT.of4T
        (BT.of8 6169 5145 3666 2009 1124 2278 3686 4830) (BT.of8 5629 6079 6197 5988 5431 4501 3194 1616)
        (BT.of8 1079 2894 4897 6651 7923 8539 8402 7501) (BT.of8 5924 3860 1699 1606 3531 5189 6237 6564)⟩)))
      (BT.node
        (BT.leaf (⟨2, 0, 5, 7512396748, 6975224242, 3013039494,
      BT.of4T
        (BT.of8 7368 6496 4999 3091 1200 1623 3345 4750) (BT.of8 5647 5994 5827 5233 4316 3172 1888 766)
        (BT.of8 1529 3102 4711 6169 7304 7952 7988 7350) (BT.of8 6065 4273 2359 1926 3646 5484 6837 7491)⟩))
        (BT.leaf (⟨2, 0, 4, 8699868694, 8773422394, 3474949577,
      BT.of4T
        (BT.of8 6795 5895 4366 2423 705 2154 4002 5455) (BT.of8 6383 6750 6592 5989 5041 3837 2445 959)
        (BT.of8 1004 2687 4401 5952 7167 7883 7974 7377) (BT.of8 6113 4298 2196 1244 3072 4950 6302 6941)⟩))))
    (BT.node
      (BT.node
        (BT.leaf (⟨2, 1, 3, 10063172484, 10535019704, 2537308556,
      BT.of4T
        (BT.of8 6248 5154 3577 1748 688 2277 3861 5133) (BT.of8 6046 6598 6803 6661 6149 5244 3944 2332)
        (BT.of8 1046 2315 4278 6039 7329 7968 7853 6974) (BT.of8 5415 3354 1154 1679 3742 5397 6415 6698)⟩))
        (BT.leaf (⟨2, 1, 2, 10010095737, 9232885818, 1929212712,
      BT.of4T
        (BT.of8 6884 5759 4144 2264 725 1953 3593 4956) (BT.of8 5977 6647 6970 6938 6524 5695 4444 2822)
        (BT.of8 1087 1589 3527 5281 6566 7203 7088 6212) (BT.of8 4659 2616 721 2356 4449 6096 7098 7361)⟩)))
      (BT.node
        (BT.leaf (⟨2, 0, 3, 9905898282, 9960938249, 4343615469,
      BT.of4T
        (BT.of8 6819 5883 4318 2353 822 2403 4298 5809) (BT.of8 6801 7237 7149 6613 5724 4564 3192 1667)
        (BT.of8 539 1993 3730 5320 6578 7337 7470 6911) (BT.of8 5678 3879 1744 1069 3162 5056 6390 7000)⟩))
        (BT.node
          (BT.leaf (⟨2, 0, 2, 8910597350, 8818352341, 2630108050,
      BT.of4T
        (BT.of8 7422 6470 4898 2957 1367 2319 4138 5674) (BT.of8 6723 7236 7241 6810 6031 4979 3706 2253)
        (BT.of8 778 1336 3004 4568 5815 6573 6710 6160) (BT.of8 4939 3161 1123 1652 3828 5712 7030 7621)⟩))
          (BT.leaf (⟨1, 0, 0, 6885077643, 8093471458, 1398490246,
      BT.of4T
        (BT.of8 8238 7189 5570 3603 1641 1346 2921 4362) (BT.of8 5416 6056 6311 6221 5814 5094 4062 2755)
        (BT.of8 1407 1457 2977 4524 5722 6368 6334 5578) (BT.of8 4154 2255 1039 2941 5130 6937 8127 8572)⟩))))))

private theorem check_cells_13 : cells_13.all (checkCell 32 7 2 29 200 intTree_13) = true := by decide

private theorem check_cover_13 : checkCover 2 cells_13 = true := by decide

def intTree_14 : BT CellIv7 :=
  BT.of8T
    (BT.of4
      (⟨⟨104276973539, 104276973588⟩, ⟨27667328703, 27667328731⟩, ⟨-8276113041, -8276113020⟩, ⟨29114005326, 29114005347⟩, ⟨-2829791097, -2829791076⟩, ⟨4185425692, 4185425696⟩, ⟨-832532934, -832532932⟩⟩)
      (⟨⟨76529056779, 76529056804⟩, ⟨15776967192, 15776967234⟩, ⟨-18723075665, -18723075630⟩, ⟨23761167948, 23761167990⟩, ⟨-7096255397, -7096255362⟩, ⟨3548232570, 3548232576⟩, ⟨-2370853212, -2370853206⟩⟩)
      (⟨⟨37287576540, 37287576565⟩, ⟨2076974354, 2076974389⟩, ⟨-16232892886, -16232892851⟩, ⟨14688315915, 14688315943⟩, ⟨-7669813697, -7669813662⟩, ⟨2370853206, 2370853210⟩, ⟨-3548232576, -3548232570⟩⟩)
      (⟨⟨9539659756, 9539659805⟩, ⟨-2212784014, -2212783972⟩, ⟨-5330605217, -5330605168⟩, ⟨4617321233, 4617321289⟩, ⟨-3545409791, -3545409756⟩, ⟨832532932, 832532934⟩, ⟨-4185425696, -4185425692⟩⟩))
    (BT.of4
      (⟨⟨9539659756, 9539659805⟩, ⟨5330605168, 5330605203⟩, ⟨2212783972, 2212784028⟩, ⟨-3545409791, -3545409742⟩, ⟨4617321254, 4617321289⟩, ⟨-832532934, -832532932⟩, ⟨-4185425696, -4185425692⟩⟩)
      (⟨⟨37287576540, 37287576565⟩, ⟨16232892851, 16232892886⟩, ⟨-2076974389, -2076974354⟩, ⟨-7669813697, -7669813662⟩, ⟨14688315915, 14688315943⟩, ⟨-2370853212, -2370853206⟩, ⟨-3548232576, -3548232570⟩⟩)
      (⟨⟨76529056779, 76529056804⟩, ⟨18723075630, 18723075665⟩, ⟨-15776967234, -15776967192⟩, ⟨-7096255397, -7096255362⟩, ⟨23761167948, 23761167990⟩, ⟨-3548232576, -3548232570⟩, ⟨-2370853210, -2370853206⟩⟩)
      (⟨⟨104276973539, 104276973588⟩, ⟨8276113020, 8276113041⟩, ⟨-27667328731, -27667328703⟩, ⟨-2829791097, -2829791076⟩, ⟨29114005326, 29114005347⟩, ⟨-4185425696, -4185425692⟩, ⟨-832532934, -832532932⟩⟩))
    (BT.of4
      (⟨⟨104276973539, 104276973588⟩, ⟨-8276113041, -8276113020⟩, ⟨-27667328731, -27667328703⟩, ⟨2829791076, 2829791097⟩, ⟨29114005326, 29114005347⟩, ⟨-4185425696, -4185425692⟩, ⟨832532932, 832532934⟩⟩)
      (⟨⟨76529056779, 76529056804⟩, ⟨-18723075665, -18723075630⟩, ⟨-15776967234, -15776967192⟩, ⟨7096255362, 7096255397⟩, ⟨23761167948, 23761167990⟩, ⟨-3548232576, -3548232570⟩, ⟨2370853206, 2370853212⟩⟩)
      (⟨⟨37287576540, 37287576565⟩, ⟨-16232892886, -16232892851⟩, ⟨-2076974389, -2076974354⟩, ⟨7669813662, 7669813697⟩, ⟨14688315915, 14688315943⟩, ⟨-2370853210, -2370853206⟩, ⟨3548232570, 3548232576⟩⟩)
      (⟨⟨9539659756, 9539659805⟩, ⟨-5330605217, -5330605168⟩, ⟨2212783972, 2212784014⟩, ⟨3545409756, 3545409791⟩, ⟨4617321233, 4617321289⟩, ⟨-832532934, -832532932⟩, ⟨4185425692, 4185425696⟩⟩))
    (BT.of4
      (⟨⟨9539659756, 9539659805⟩, ⟨2212783972, 2212784028⟩, ⟨-5330605203, -5330605168⟩, ⟨-4617321289, -4617321254⟩, ⟨-3545409791, -3545409742⟩, ⟨832532932, 832532934⟩, ⟨4185425692, 4185425696⟩⟩)
      (⟨⟨37287576540, 37287576565⟩, ⟨-2076974389, -2076974354⟩, ⟨-16232892886, -16232892851⟩, ⟨-14688315943, -14688315915⟩, ⟨-7669813697, -7669813662⟩, ⟨2370853206, 2370853212⟩, ⟨3548232570, 3548232576⟩⟩)
      (⟨⟨76529056779, 76529056804⟩, ⟨-15776967234, -15776967192⟩, ⟨-18723075665, -18723075630⟩, ⟨-23761167990, -23761167948⟩, ⟨-7096255397, -7096255362⟩, ⟨3548232570, 3548232576⟩, ⟨2370853206, 2370853210⟩⟩)
      (⟨⟨104276973539, 104276973588⟩, ⟨-27667328731, -27667328703⟩, ⟨-8276113041, -8276113020⟩, ⟨-29114005347, -29114005326⟩, ⟨-2829791097, -2829791076⟩, ⟨4185425692, 4185425696⟩, ⟨832532932, 832532934⟩⟩))
    (BT.of4
      (⟨⟨104276973539, 104276973588⟩, ⟨-27667328731, -27667328703⟩, ⟨8276113020, 8276113041⟩, ⟨-29114005347, -29114005326⟩, ⟨2829791076, 2829791097⟩, ⟨4185425692, 4185425696⟩, ⟨-832532934, -832532932⟩⟩)
      (⟨⟨76529056779, 76529056804⟩, ⟨-15776967234, -15776967192⟩, ⟨18723075630, 18723075665⟩, ⟨-23761167990, -23761167948⟩, ⟨7096255362, 7096255397⟩, ⟨3548232570, 3548232576⟩, ⟨-2370853212, -2370853206⟩⟩)
      (⟨⟨37287576540, 37287576565⟩, ⟨-2076974389, -2076974354⟩, ⟨16232892851, 16232892886⟩, ⟨-14688315943, -14688315915⟩, ⟨7669813662, 7669813697⟩, ⟨2370853206, 2370853210⟩, ⟨-3548232576, -3548232570⟩⟩)
      (⟨⟨9539659756, 9539659805⟩, ⟨2212783972, 2212784014⟩, ⟨5330605168, 5330605217⟩, ⟨-4617321289, -4617321233⟩, ⟨3545409756, 3545409791⟩, ⟨832532932, 832532934⟩, ⟨-4185425696, -4185425692⟩⟩))
    (BT.of4
      (⟨⟨9539659756, 9539659805⟩, ⟨-5330605203, -5330605168⟩, ⟨-2212784028, -2212783972⟩, ⟨3545409742, 3545409791⟩, ⟨-4617321289, -4617321254⟩, ⟨-832532934, -832532932⟩, ⟨-4185425696, -4185425692⟩⟩)
      (⟨⟨37287576540, 37287576565⟩, ⟨-16232892886, -16232892851⟩, ⟨2076974354, 2076974389⟩, ⟨7669813662, 7669813697⟩, ⟨-14688315943, -14688315915⟩, ⟨-2370853212, -2370853206⟩, ⟨-3548232576, -3548232570⟩⟩)
      (⟨⟨76529056779, 76529056804⟩, ⟨-18723075665, -18723075630⟩, ⟨15776967192, 15776967234⟩, ⟨7096255362, 7096255397⟩, ⟨-23761167990, -23761167948⟩, ⟨-3548232576, -3548232570⟩, ⟨-2370853210, -2370853206⟩⟩)
      (⟨⟨104276973539, 104276973588⟩, ⟨-8276113041, -8276113020⟩, ⟨27667328703, 27667328731⟩, ⟨2829791076, 2829791097⟩, ⟨-29114005347, -29114005326⟩, ⟨-4185425696, -4185425692⟩, ⟨-832532934, -832532932⟩⟩))
    (BT.of4
      (⟨⟨104276973539, 104276973588⟩, ⟨8276113020, 8276113041⟩, ⟨27667328703, 27667328731⟩, ⟨-2829791097, -2829791076⟩, ⟨-29114005347, -29114005326⟩, ⟨-4185425696, -4185425692⟩, ⟨832532932, 832532934⟩⟩)
      (⟨⟨76529056779, 76529056804⟩, ⟨18723075630, 18723075665⟩, ⟨15776967192, 15776967234⟩, ⟨-7096255397, -7096255362⟩, ⟨-23761167990, -23761167948⟩, ⟨-3548232576, -3548232570⟩, ⟨2370853206, 2370853212⟩⟩)
      (⟨⟨37287576540, 37287576565⟩, ⟨16232892851, 16232892886⟩, ⟨2076974354, 2076974389⟩, ⟨-7669813697, -7669813662⟩, ⟨-14688315943, -14688315915⟩, ⟨-2370853210, -2370853206⟩, ⟨3548232570, 3548232576⟩⟩)
      (⟨⟨9539659756, 9539659805⟩, ⟨5330605168, 5330605217⟩, ⟨-2212784014, -2212783972⟩, ⟨-3545409791, -3545409756⟩, ⟨-4617321289, -4617321233⟩, ⟨-832532934, -832532932⟩, ⟨4185425692, 4185425696⟩⟩))
    (BT.of4
      (⟨⟨9539659756, 9539659805⟩, ⟨-2212784028, -2212783972⟩, ⟨5330605168, 5330605203⟩, ⟨4617321254, 4617321289⟩, ⟨3545409742, 3545409791⟩, ⟨832532932, 832532934⟩, ⟨4185425692, 4185425696⟩⟩)
      (⟨⟨37287576540, 37287576565⟩, ⟨2076974354, 2076974389⟩, ⟨16232892851, 16232892886⟩, ⟨14688315915, 14688315943⟩, ⟨7669813662, 7669813697⟩, ⟨2370853206, 2370853212⟩, ⟨3548232570, 3548232576⟩⟩)
      (⟨⟨76529056779, 76529056804⟩, ⟨15776967192, 15776967234⟩, ⟨18723075630, 18723075665⟩, ⟨23761167948, 23761167990⟩, ⟨7096255362, 7096255397⟩, ⟨3548232570, 3548232576⟩, ⟨2370853206, 2370853210⟩⟩)
      (⟨⟨104276973539, 104276973588⟩, ⟨27667328703, 27667328731⟩, ⟨8276113020, 8276113041⟩, ⟨29114005326, 29114005347⟩, ⟨2829791076, 2829791097⟩, ⟨4185425692, 4185425696⟩, ⟨832532932, 832532934⟩⟩))

private theorem check_intTree_14 : intTree_14 = buildIntTree 1 4 7 2 1 1 32 5 0 := by decide

def cells_14 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨1, 1, 3, 7638180245, 7871365949, 442223718,
      BT.of4T
        (BT.of8 6730 5726 4194 2391 1056 2253 3971 5306) (BT.of8 5955 5725 4563 2638 1104 3047 5247 6659)
        (BT.of8 6923 5932 3863 1547 2923 5644 7669 8536) (BT.of8 8096 6466 4015 1643 2625 4820 6359 6991)⟩))
      (BT.leaf (⟨1, 1, 2, 5467487330, 6195234749, 1960980945,
      BT.of4T
        (BT.of8 5334 4460 3267 2239 2239 3267 4460 5334) (BT.of8 5592 5034 3607 1513 1642 4291 6612 8067)
        (BT.of8 8333 7320 5230 2788 2788 5230 7320 8333) (BT.of8 8067 6612 4291 1642 1513 3607 5034 5592)⟩)))
    (BT.node
      (BT.leaf (⟨1, 1, 1, 7638180250, 7871365945, 442223719,
      BT.of4T
        (BT.of8 5306 3971 2253 1056 2391 4194 5726 6730) (BT.of8 6991 6359 4820 2625 1643 4015 6466 8096)
        (BT.of8 8536 7669 5644 2923 1547 3863 5932 6923) (BT.of8 6659 5247 3047 1104 2638 4563 5725 5955)⟩))
      (BT.leaf (⟨1, 1, 0, 7354721887, 7136019886, 288811369,
      BT.of4T
        (BT.of8 6707 5354 3463 1349 1349 3463 5354 6707) (BT.of8 7286 6919 5571 3400 1104 2644 5061 6694)
        (BT.of8 7166 6357 4408 1780 1780 4408 6357 7166) (BT.of8 6694 5061 2644 1104 3400 5571 6919 7286)⟩))))
  (BT.node
    (BT.node
      (BT.leaf (⟨1, 0, 3, 5467487330, 6195234749, 1960980945,
      BT.of4T
        (BT.of8 8067 6612 4291 1642 1513 3607 5034 5592) (BT.of8 5334 4460 3267 2239 2239 3267 4460 5334)
        (BT.of8 5592 5034 3607 1513 1642 4291 6612 8067) (BT.of8 8333 7320 5230 2788 2788 5230 7320 8333)⟩))
      (BT.leaf (⟨1, 0, 2, 7638180250, 7871365945, 442223719,
      BT.of4T
        (BT.of8 6659 5247 3047 1104 2638 4563 5725 5955) (BT.of8 5306 3971 2253 1056 2391 4194 5726 6730)
        (BT.of8 6991 6359 4820 2625 1643 4015 6466 8096) (BT.of8 8536 7669 5644 2923 1547 3863 5932 6923)⟩)))
    (BT.node
      (BT.leaf (⟨1, 0, 1, 7354721887, 7136019886, 288811369,
      BT.of4T
        (BT.of8 6694 5061 2644 1104 3400 5571 6919 7286) (BT.of8 6707 5354 3463 1349 1349 3463 5354 6707)
        (BT.of8 7286 6919 5571 3400 1104 2644 5061 6694) (BT.of8 7166 6357 4408 1780 1780 4408 6357 7166)⟩))
      (BT.leaf (⟨1, 0, 0, 7638180245, 7871365949, 442223718,
      BT.of4T
        (BT.of8 8096 6466 4015 1643 2625 4820 6359 6991) (BT.of8 6730 5726 4194 2391 1056 2253 3971 5306)
        (BT.of8 5955 5725 4563 2638 1104 3047 5247 6659) (BT.of8 6923 5932 3863 1547 2923 5644 7669 8536)⟩))))

private theorem check_cells_14 : cells_14.all (checkCell 32 7 2 29 200 intTree_14) = true := by decide

private theorem check_cover_14 : checkCover 1 cells_14 = true := by decide

def intTree_21 : BT CellIv7 :=
  BT.node
  (BT.of8T
    (BT.of4
      (⟨⟨40855600162, 40855600199⟩, ⟨14663474452, 14663474481⟩, ⟨-1808199807, -1808199779⟩, ⟨11159340380, 11159340402⟩, ⟨822996401, 822996423⟩, ⟨2092712846, 2092712850⟩, ⟨-416266468, -416266466⟩⟩)
      (⟨⟨40669766020, 40669766093⟩, ⟨13751725681, 13751725717⟩, ⟨-5303454810, -5303454781⟩, ⟨10891569313, 10891569350⟩, ⟨2445275097, 2445275124⟩, ⟨1774116284, 1774116288⟩, ⟨-1185426606, -1185426602⟩⟩)
      (⟨⟨40299887476, 40299887531⟩, ⟨11993256307, 11993256335⟩, ⟨-8444380225, -8444380190⟩, ⟨10364766240, 10364766267⟩, ⟨3997246518, 3997246550⟩, ⟨1185426602, 1185426606⟩, ⟨-1774116288, -1774116284⟩⟩)
      (⟨⟨39749526640, 39749526695⟩, ⟨9513040915, 9513040951⟩, ⟨-11024370452, -11024370416⟩, ⟨9596088333, 9596088366⟩, ⟨5434791511, 5434791543⟩, ⟨416266466, 416266468⟩, ⟨-2092712850, -2092712846⟩⟩))
    (BT.of4
      (⟨⟨39023983756, 39023983811⟩, ⟨6486254789, 6486254817⟩, ⟨-12878736889, -12878736853⟩, ⟨8610481309, 8610481341⟩, ⟨6717810876, 6717810908⟩, ⟨-416266468, -416266466⟩, ⟨-2092712850, -2092712846⟩⟩)
      (⟨⟨38130246226, 38130246281⟩, ⟨3124664337, 3124664366⟩, ⟨-13896681103, -13896681075⟩, ⟨7439765024, 7439765056⟩, ⟨7811620507, 7811620540⟩, ⟨-1185426606, -1185426602⟩, ⟨-1774116288, -1774116284⟩⟩)
      (⟨⟨37076921236, 37076921309⟩, ⟨-339730933, -339730904⟩, ⟨-14028957650, -14028957614⟩, ⟨6121468977, 6121469009⟩, ⟨8688143499, 8688143531⟩, ⟨-1774116288, -1774116284⟩, ⟨-1185426606, -1185426602⟩⟩)
      (⟨⟨35874152866, 35874152939⟩, ⟨-3672468441, -3672468413⟩, ⟨-13290638557, -13290638529⟩, ⟨4697461893, 4697461931⟩, ⟨9326854664, 9326854696⟩, ⟨-2092712850, -2092712846⟩, ⟨-416266468, -416266466⟩⟩))
    (BT.of4
      (⟨⟨34533524440, 34533524513⟩, ⟨-6654359062, -6654359034⟩, ⟨-11758798406, -11758798378⟩, ⟨3212427474, 3212427507⟩, ⟨9715442613, 9715442646⟩, ⟨-2092712850, -2092712846⟩, ⟨416266466, 416266468⟩⟩)
      (⟨⟨33067946962, 33067947017⟩, ⟨-9097757116, -9097757088⟩, ⟨-9565358241, -9565358206⟩, ⟨1712243838, 1712243865⟩, ⟨9850165027, 9850165065⟩, ⟨-1774116288, -1774116284⟩, ⟨1185426602, 1185426606⟩⟩)
      (⟨⟨31491534700, 31491534773⟩, ⟨-10860062815, -10860062779⟩, ⟨-6885724618, -6885724596⟩, ⟨242328286, 242328324⟩, ⟨9735884718, 9735884745⟩, ⟨-1185426606, -1185426602⟩, ⟨1774116284, 1774116288⟩⟩)
      (⟨⟨29819469412, 29819469467⟩, ⟨-11853396371, -11853396336⟩, ⟨-3924202197, -3924202161⟩, ⟨-1153990242, -1153990215⟩, ⟨9385786048, 9385786080⟩, ⟨-416266468, -416266466⟩, ⟨2092712846, 2092712850⟩⟩))
    (BT.of4
      (⟨⟨28067853952, 28067854025⟩, ⟨-12049710969, -12049710934⟩, ⟨-897416064, -897416035⟩, ⟨-2437009613, -2437009575⟩, ⟨8820783594, 8820783627⟩, ⟨416266466, 416266468⟩, ⟨2092712846, 2092712850⟩⟩)
      (⟨⟨26253557380, 26253557435⟩, ⟨-11480998514, -11480998485⟩, ⟨1982867345, 1982867380⟩, ⟨-3572045698, -3572045671⟩, ⟨8068646546, 8068646578⟩, ⟨1185426602, 1185426606⟩, ⟨1774116284, 1774116288⟩⟩)
      (⟨⟨24394052350, 24394052405⟩, ⟨-10234655343, -10234655308⟩, ⟨4526098380, 4526098408⟩, ⟨-4530624569, -4530624537⟩, ⟨7162873262, 7162873294⟩, ⟨1774116284, 1774116288⟩, ⟨1185426602, 1185426606⟩⟩)
      (⟨⟨22507246900, 22507246937⟩, ⟨-8444479302, -8444479274⟩, ⟨6577144487, 6577144515⟩, ⟨-5291430794, -5291430772⟩, ⟨6141359666, 6141359687⟩, ⟨2092712846, 2092712850⟩, ⟨416266466, 416266468⟩⟩))
    (BT.of4
      (⟨⟨20611312012, 20611312049⟩, ⟨-6278130186, -6278130158⟩, ⟨8027194957, 8027194985⟩, ⟨-5840977138, -5840977116⟩, ⟨5044913186, 5044913207⟩, ⟨2092712846, 2092712850⟩, ⟨-416266468, -416266466⟩⟩)
      (⟨⟨18724506544, 18724506599⟩, ⟨-3922172527, -3922172492⟩, ⟨8820525155, 8820525183⟩, ⟨-6173971180, -6173971147⟩, ⟨3915669652, 3915669684⟩, ⟨1774116284, 1774116288⟩, ⟨-1185426606, -1185426602⟩⟩)
      (⟨⟨16865001514, 16865001569⟩, ⟨-1566008765, -1566008737⟩, ⟨8956638012, 8956638047⟩, ⟨-6293366239, -6293366212⟩, ⟨2795474019, 2795474051⟩, ⟨1185426602, 1185426606⟩, ⟨-1774116288, -1774116284⟩⟩)
      (⟨⟨15050704924, 15050704997⟩, ⟨613913430, 613913466⟩, ⟨8487700398, 8487700433⟩, ⟨-6210096287, -6210096250⟩, ⟨1724287215, 1724287242⟩, ⟨416266466, 416266468⟩, ⟨-2092712850, -2092712846⟩⟩))
    (BT.of4
      (⟨⟨13299089482, 13299089537⟩, ⟨2468279874, 2468279903⟩, ⟨7511595306, 7511595342⟩, ⟨-5942506169, -5942506137⟩, ⟨738680186, 738680218⟩, ⟨-416266468, -416266466⟩, ⟨-2092712850, -2092712846⟩⟩)
      (⟨⟨11627024176, 11627024249⟩, ⟨3886292112, 3886292148⟩, ⟨6161282632, 6161282654⟩, ⟨-5515500851, -5515500813⟩, ⟨-129527192, -129527165⟩, ⟨-1185426606, -1185426602⟩, ⟨-1774116288, -1774116284⟩⟩)
      (⟨⟨10050611932, 10050611987⟩, ⟨4803330313, 4803330341⟩, ⟨4591469594, 4591469629⟩, ⟨-4959447475, -4959447448⟩, ⟨-854430689, -854430652⟩, ⟨-1774116288, -1774116284⟩, ⟨-1185426606, -1185426602⟩⟩)
      (⟨⟨8585034418, 8585034491⟩, ⟨5204308564, 5204308592⟩, ⟨2963811054, 2963811083⟩, ⟨-4308873981, -4308873949⟩, ⟨-1416965301, -1416965264⟩, ⟨-2092712850, -2092712846⟩, ⟨-416266468, -416266466⟩⟩))
    (BT.of4
      (⟨⟨7244406010, 7244406101⟩, ⟨5122518882, 5122518911⟩, ⟨1431970903, 1431970932⟩, ⟨-3601015451, -3601015419⟩, ⟨-1805553240, -1805553208⟩, ⟨-2092712850, -2092712846⟩, ⟨416266466, 416266468⟩⟩)
      (⟨⟨6041637640, 6041637713⟩, ⟨4634157679, 4634157708⟩, ⟨127870185, 127870221⟩, ⟨-2874265399, -2874265366⟩, ⟨-2016452218, -2016452186⟩, ⟨-1774116288, -1774116284⟩, ⟨1185426602, 1185426606⟩⟩)
      (⟨⟨4988312668, 4988312723⟩, ⟨3849106301, 3849106330⟩, ⟨-849673853, -849673824⟩, ⟨-2166592529, -2166592497⟩, ⟨-2053791402, -2053791370⟩, ⟨-1185426606, -1185426602⟩, ⟨1774116284, 1774116288⟩⟩)
      (⟨⟨4094575138, 4094575193⟩, ⟨2898861644, 2898861679⟩, ⟨-1442939385, -1442939350⟩, ⟨-1513984957, -1513984930⟩, ⟨-1929294987, -1929294954⟩, ⟨-416266468, -416266466⟩, ⟨2092712846, 2092712850⟩⟩))
    (BT.of4
      (⟨⟨3369032254, 3369032309⟩, ⟨1922756553, 1922756588⟩, ⟨-1639253983, -1639253955⟩, ⟨-948982503, -948982471⟩, ⟨-1661704874, -1661704836⟩, ⟨416266466, 416266468⟩, ⟨2092712846, 2092712850⟩⟩)
      (⟨⟨2818671418, 2818671473⟩, ⟨1053750915, 1053750944⟩, ⟨-1470609558, -1470609523⟩, ⟨-499354357, -499354330⟩, ⟨-1275926009, -1275925977⟩, ⟨1185426602, 1185426606⟩, ⟨1774116284, 1774116288⟩⟩)
      (⟨⟨2448792856, 2448792929⟩, ⟨405102118, 405102154⟩, ⟨-1009028035, -1009028006⟩, ⟨-186973634, -186973596⟩, ⟨-801928514, -801928486⟩, ⟨1774116284, 1774116288⟩, ⟨1185426602, 1185426606⟩⟩)
      (⟨⟨2262958750, 2262958787⟩, ⟨59134980, 59135008⟩, ⟨-358149337, -358149309⟩, ⟨-26932493, -26932471⟩, ⟨-273450079, -273450057⟩, ⟨2092712846, 2092712850⟩, ⟨416266466, 416266468⟩⟩)))
  (BT.of8T
    (BT.of4
      (⟨⟨2262958750, 2262958787⟩, ⟨59134980, 59135008⟩, ⟨358149309, 358149337⟩, ⟨-26932493, -26932471⟩, ⟨273450057, 273450079⟩, ⟨2092712846, 2092712850⟩, ⟨-416266468, -416266466⟩⟩)
      (⟨⟨2448792856, 2448792929⟩, ⟨405102118, 405102154⟩, ⟨1009028006, 1009028035⟩, ⟨-186973634, -186973596⟩, ⟨801928486, 801928514⟩, ⟨1774116284, 1774116288⟩, ⟨-1185426606, -1185426602⟩⟩)
      (⟨⟨2818671418, 2818671473⟩, ⟨1053750915, 1053750944⟩, ⟨1470609523, 1470609558⟩, ⟨-499354357, -499354330⟩, ⟨1275925977, 1275926009⟩, ⟨1185426602, 1185426606⟩, ⟨-1774116288, -1774116284⟩⟩)
      (⟨⟨3369032254, 3369032309⟩, ⟨1922756553, 1922756588⟩, ⟨1639253948, 1639253983⟩, ⟨-948982503, -948982471⟩, ⟨1661704836, 1661704868⟩, ⟨416266466, 416266468⟩, ⟨-2092712850, -2092712846⟩⟩))
    (BT.of4
      (⟨⟨4094575138, 4094575193⟩, ⟨2898861644, 2898861672⟩, ⟨1442939350, 1442939385⟩, ⟨-1513984957, -1513984925⟩, ⟨1929294954, 1929294987⟩, ⟨-416266468, -416266466⟩, ⟨-2092712850, -2092712846⟩⟩)
      (⟨⟨4988312668, 4988312723⟩, ⟨3849106301, 3849106330⟩, ⟨849673824, 849673853⟩, ⟨-2166592529, -2166592497⟩, ⟨2053791370, 2053791402⟩, ⟨-1185426606, -1185426602⟩, ⟨-1774116288, -1774116284⟩⟩)
      (⟨⟨6041637640, 6041637713⟩, ⟨4634157679, 4634157708⟩, ⟨-127870221, -127870185⟩, ⟨-2874265399, -2874265366⟩, ⟨2016452186, 2016452218⟩, ⟨-1774116288, -1774116284⟩, ⟨-1185426606, -1185426602⟩⟩)
      (⟨⟨7244406010, 7244406083⟩, ⟨5122518882, 5122518911⟩, ⟨-1431970932, -1431970903⟩, ⟨-3601015451, -3601015413⟩, ⟨1805553213, 1805553246⟩, ⟨-2092712850, -2092712846⟩, ⟨-416266468, -416266466⟩⟩))
    (BT.of4
      (⟨⟨8585034436, 8585034509⟩, ⟨5204308564, 5204308592⟩, ⟨-2963811083, -2963811054⟩, ⟨-4308873987, -4308873954⟩, ⟨1416965264, 1416965296⟩, ⟨-2092712850, -2092712846⟩, ⟨416266466, 416266468⟩⟩)
      (⟨⟨10050611932, 10050611987⟩, ⟨4803330313, 4803330341⟩, ⟨-4591469629, -4591469594⟩, ⟨-4959447475, -4959447448⟩, ⟨854430652, 854430689⟩, ⟨-1774116288, -1774116284⟩, ⟨1185426602, 1185426606⟩⟩)
      (⟨⟨11627024176, 11627024249⟩, ⟨3886292112, 3886292148⟩, ⟨-6161282654, -6161282632⟩, ⟨-5515500851, -5515500813⟩, ⟨129527165, 129527192⟩, ⟨-1185426606, -1185426602⟩, ⟨1774116284, 1774116288⟩⟩)
      (⟨⟨13299089482, 13299089537⟩, ⟨2468279868, 2468279903⟩, ⟨-7511595342, -7511595306⟩, ⟨-5942506164, -5942506137⟩, ⟨-738680218, -738680186⟩, ⟨-416266468, -416266466⟩, ⟨2092712846, 2092712850⟩⟩))
    (BT.of4
      (⟨⟨15050704924, 15050704997⟩, ⟨613913430, 613913466⟩, ⟨-8487700426, -8487700398⟩, ⟨-6210096287, -6210096250⟩, ⟨-1724287242, -1724287210⟩, ⟨416266466, 416266468⟩, ⟨2092712846, 2092712850⟩⟩)
      (⟨⟨16865001514, 16865001569⟩, ⟨-1566008765, -1566008737⟩, ⟨-8956638047, -8956638012⟩, ⟨-6293366239, -6293366212⟩, ⟨-2795474051, -2795474019⟩, ⟨1185426602, 1185426606⟩, ⟨1774116284, 1774116288⟩⟩)
      (⟨⟨18724506544, 18724506599⟩, ⟨-3922172527, -3922172492⟩, ⟨-8820525183, -8820525155⟩, ⟨-6173971180, -6173971147⟩, ⟨-3915669684, -3915669652⟩, ⟨1774116284, 1774116288⟩, ⟨1185426602, 1185426606⟩⟩)
      (⟨⟨20611312012, 20611312049⟩, ⟨-6278130186, -6278130158⟩, ⟨-8027194985, -8027194957⟩, ⟨-5840977138, -5840977116⟩, ⟨-5044913207, -5044913186⟩, ⟨2092712846, 2092712850⟩, ⟨416266466, 416266468⟩⟩))
    (BT.of4
      (⟨⟨22507246900, 22507246937⟩, ⟨-8444479302, -8444479274⟩, ⟨-6577144515, -6577144487⟩, ⟨-5291430794, -5291430772⟩, ⟨-6141359687, -6141359666⟩, ⟨2092712846, 2092712850⟩, ⟨-416266468, -416266466⟩⟩)
      (⟨⟨24394052350, 24394052405⟩, ⟨-10234655343, -10234655308⟩, ⟨-4526098408, -4526098380⟩, ⟨-4530624569, -4530624537⟩, ⟨-7162873294, -7162873262⟩, ⟨1774116284, 1774116288⟩, ⟨-1185426606, -1185426602⟩⟩)
      (⟨⟨26253557380, 26253557435⟩, ⟨-11480998514, -11480998485⟩, ⟨-1982867380, -1982867345⟩, ⟨-3572045698, -3572045671⟩, ⟨-8068646578, -8068646546⟩, ⟨1185426602, 1185426606⟩, ⟨-1774116288, -1774116284⟩⟩)
      (⟨⟨28067853952, 28067854025⟩, ⟨-12049710969, -12049710934⟩, ⟨897416035, 897416070⟩, ⟨-2437009613, -2437009575⟩, ⟨-8820783621, -8820783594⟩, ⟨416266466, 416266468⟩, ⟨-2092712850, -2092712846⟩⟩))
    (BT.of4
      (⟨⟨29819469412, 29819469467⟩, ⟨-11853396364, -11853396336⟩, ⟨3924202161, 3924202197⟩, ⟨-1153990247, -1153990215⟩, ⟨-9385786080, -9385786048⟩, ⟨-416266468, -416266466⟩, ⟨-2092712850, -2092712846⟩⟩)
      (⟨⟨31491534700, 31491534773⟩, ⟨-10860062815, -10860062779⟩, ⟨6885724596, 6885724618⟩, ⟨242328286, 242328324⟩, ⟨-9735884745, -9735884718⟩, ⟨-1185426606, -1185426602⟩, ⟨-1774116288, -1774116284⟩⟩)
      (⟨⟨33067946962, 33067947017⟩, ⟨-9097757116, -9097757088⟩, ⟨9565358206, 9565358241⟩, ⟨1712243838, 1712243865⟩, ⟨-9850165065, -9850165027⟩, ⟨-1774116288, -1774116284⟩, ⟨-1185426606, -1185426602⟩⟩)
      (⟨⟨34533524458, 34533524531⟩, ⟨-6654359062, -6654359034⟩, ⟨11758798378, 11758798406⟩, ⟨3212427469, 3212427501⟩, ⟨-9715442646, -9715442608⟩, ⟨-2092712850, -2092712846⟩, ⟨-416266468, -416266466⟩⟩))
    (BT.of4
      (⟨⟨35874152848, 35874152939⟩, ⟨-3672468441, -3672468413⟩, ⟨13290638529, 13290638557⟩, ⟨4697461899, 4697461931⟩, ⟨-9326854701, -9326854669⟩, ⟨-2092712850, -2092712846⟩, ⟨416266466, 416266468⟩⟩)
      (⟨⟨37076921236, 37076921309⟩, ⟨-339730933, -339730904⟩, ⟨14028957614, 14028957650⟩, ⟨6121468977, 6121469009⟩, ⟨-8688143531, -8688143499⟩, ⟨-1774116288, -1774116284⟩, ⟨1185426602, 1185426606⟩⟩)
      (⟨⟨38130246226, 38130246281⟩, ⟨3124664337, 3124664366⟩, ⟨13896681075, 13896681103⟩, ⟨7439765024, 7439765056⟩, ⟨-7811620540, -7811620507⟩, ⟨-1185426606, -1185426602⟩, ⟨1774116284, 1774116288⟩⟩)
      (⟨⟨39023983756, 39023983811⟩, ⟨6486254789, 6486254824⟩, ⟨12878736853, 12878736889⟩, ⟨8610481309, 8610481336⟩, ⟨-6717810908, -6717810876⟩, ⟨-416266468, -416266466⟩, ⟨2092712846, 2092712850⟩⟩))
    (BT.of4
      (⟨⟨39749526640, 39749526695⟩, ⟨9513040915, 9513040951⟩, ⟨11024370416, 11024370445⟩, ⟨9596088333, 9596088366⟩, ⟨-5434791548, -5434791511⟩, ⟨416266466, 416266468⟩, ⟨2092712846, 2092712850⟩⟩)
      (⟨⟨40299887476, 40299887531⟩, ⟨11993256307, 11993256335⟩, ⟨8444380190, 8444380225⟩, ⟨10364766240, 10364766267⟩, ⟨-3997246550, -3997246518⟩, ⟨1185426602, 1185426606⟩, ⟨1774116284, 1774116288⟩⟩)
      (⟨⟨40669766020, 40669766093⟩, ⟨13751725681, 13751725717⟩, ⟨5303454781, 5303454810⟩, ⟨10891569313, 10891569350⟩, ⟨-2445275124, -2445275097⟩, ⟨1774116284, 1774116288⟩, ⟨1185426602, 1185426606⟩⟩)
      (⟨⟨40855600162, 40855600199⟩, ⟨14663474452, 14663474481⟩, ⟨1808199779, 1808199807⟩, ⟨11159340380, 11159340402⟩, ⟨-822996423, -822996401⟩, ⟨2092712846, 2092712850⟩, ⟨416266466, 416266468⟩⟩)))

private theorem check_intTree_21 : intTree_21 = buildIntTree 2 1 3 1 23 20 64 6 0 := by decide

def cells_21_0 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 3, 7, 55618686337, 44201969287, 1305788899,
      BT.of8T
        (BT.of8 5670 5568 5531 5553 5619 5709 5801 5874) (BT.of8 5912 5902 5836 5712 5528 5290 5003 4678)
        (BT.of8 4323 3949 3568 3189 2820 2467 2134 1822) (BT.of8 1531 1258 1001 760 536 340 212 233)
        (BT.of8 339 439 504 521 480 380 233 190) (BT.of8 445 819 1265 1767 2312 2888 3479 4069)
        (BT.of8 4644 5188 5685 6123 6489 6776 6976 7089) (BT.of8 7115 7060 6933 6749 6525 6282 6044 5833)⟩))
      (BT.leaf (⟨2, 3, 6, 24661708374, 18728230600, 3793364036,
      BT.of8T
        (BT.of8 5192 5054 4985 4975 5011 5074 5146 5209) (BT.of8 5252 5267 5248 5194 5107 4987 4839 4664)
        (BT.of8 4465 4243 3998 3731 3441 3127 2789 2431) (BT.of8 2055 1668 1280 906 582 406 497 709)
        (BT.of8 914 1071 1164 1185 1134 1023 885 803) (BT.of8 900 1215 1680 2236 2843 3475 4110 4727)
        (BT.of8 5308 5837 6299 6682 6978 7179 7285 7296) (BT.of8 7219 7062 6838 6565 6262 5950 5654 5395)⟩)))
    (BT.node
      (BT.leaf (⟨2, 2, 7, 19738404921, 22263448630, 605791721,
      BT.of8T
        (BT.of8 6239 5913 5616 5368 5183 5067 5014 5011) (BT.of8 5037 5072 5095 5093 5052 4969 4840 4667)
        (BT.of8 4457 4215 3951 3673 3390 3108 2833 2568) (BT.of8 2313 2069 1833 1605 1386 1182 1003 865)
        (BT.of8 788 780 826 895 963 1011 1030 1025) (BT.of8 1015 1037 1140 1358 1694 2128 2635 3193)
        (BT.of8 3781 4379 4969 5532 6052 6513 6902 7210) (BT.of8 7428 7552 7582 7521 7376 7159 6884 6570)⟩))
      (BT.node
        (BT.leaf (⟨2, 2, 6, 14499691195, 13609527652, 7886249132,
      BT.of8T
        (BT.of8 5709 5342 5014 4743 4542 4413 4352 4345) (BT.of8 4376 4427 4482 4530 4563 4575 4564 4529)
        (BT.of8 4469 4382 4268 4125 3950 3741 3496 3213) (BT.of8 2894 2539 2154 1746 1321 894 489 235)
        (BT.of8 448 772 1065 1307 1487 1603 1661 1674) (BT.of8 1669 1687 1780 1987 2319 2760 3281 3852)
        (BT.of8 4445 5037 5604 6127 6590 6978 7281 7490) (BT.of8 7603 7618 7539 7372 7129 6823 6471 6092)⟩))
        (BT.leaf (⟨2, 3, 5, 17509142794, 9795356396, 2075649885,
      BT.of8T
        (BT.of8 4527 4390 4327 4331 4390 4489 4612 4746) (BT.of8 4879 5003 5109 5192 5246 5264 5243 5175)
        (BT.of8 5058 4888 4662 4381 4046 3662 3236 2778) (BT.of8 2302 1828 1385 1027 847 904 1107 1336)
        (BT.of8 1532 1665 1725 1710 1632 1515 1410 1395) (BT.of8 1546 1876 2343 2896 3495 4106 4705 5270)
        (BT.of8 5783 6228 6595 6873 7057 7146 7142 7048) (BT.of8 6875 6634 6340 6010 5663 5321 5005 4735)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 3, 4, 16401325598, 5824090482, 1749736809,
      BT.of8T
        (BT.of8 4068 3982 3976 4045 4180 4367 4590 4834) (BT.of8 5081 5318 5531 5707 5834 5903 5905 5834)
        (BT.of8 5687 5461 5159 4785 4347 3855 3324 2772) (BT.of8 2222 1711 1295 1069 1097 1300 1551 1776)
        (BT.of8 1940 2029 2041 1986 1885 1777 1721 1783) (BT.of8 2003 2367 2835 3363 3914 4459 4976 5447)
        (BT.of8 5855 6190 6444 6612 6694 6692 6609 6455) (BT.of8 6240 5975 5675 5356 5034 4727 4452 4228)⟩))
      (BT.node
        (BT.leaf (⟨2, 2, 5, 15075423024, 7977564962, 6784488705,
      BT.of8T
        (BT.of8 5048 4695 4387 4141 3969 3875 3856 3903) (BT.of8 4002 4137 4292 4455 4614 4757 4875 4958)
        (BT.of8 4998 4987 4919 4789 4594 4333 4006 3619) (BT.of8 3177 2689 2167 1623 1076 558 275 609)
        (BT.of8 1032 1412 1727 1969 2134 2227 2259 2252) (BT.of8 2239 2262 2368 2587 2922 3355 3856 4393)
        (BT.of8 4937 5465 5953 6385 6746 7026 7217 7316) (BT.of8 7322 7239 7074 6835 6536 6190 5815 5428)⟩))
        (BT.leaf (⟨2, 2, 4, 14866078463, 5525784301, 4609973440,
      BT.of8T
        (BT.of8 4665 4390 4160 3987 3885 3861 3914 4038) (BT.of8 4219 4441 4684 4931 5164 5366 5523 5622)
        (BT.of8 5653 5608 5481 5271 4977 4603 4156 3646) (BT.of8 3083 2485 1867 1257 708 465 781 1229)
        (BT.of8 1646 1996 2268 2457 2566 2606 2593 2556) (BT.of8 2531 2561 2681 2910 3241 3649 4105 4578)
        (BT.of8 5044 5480 5868 6196 6454 6636 6739 6763) (BT.of8 6712 6592 6410 6177 5903 5602 5285 4968)⟩))))
    (BT.node
      (BT.leaf (⟨2, 3, 3, 16558988327, 6705432906, 2070738338,
      BT.of8T
        (BT.of8 4175 4160 4221 4356 4557 4811 5099 5401) (BT.of8 5696 5967 6195 6366 6467 6488 6422 6266)
        (BT.of8 6019 5685 5269 4781 4234 3644 3029 2414) (BT.of8 1832 1337 1029 1016 1229 1508 1761 1950)
        (BT.of8 2063 2095 2057 1966 1854 1769 1770 1903) (BT.of8 2174 2552 2996 3471 3947 4403 4821 5188)
        (BT.of8 5495 5737 5910 6014 6052 6029 5950 5823) (BT.of8 5656 5460 5243 5016 4791 4581 4398 4258)⟩))
      (BT.node
        (BT.leaf (⟨2, 3, 2, 19485065222, 12789352326, 3424396152,
      BT.of8T
        (BT.of8 4756 4771 4854 5006 5218 5476 5759 6044) (BT.of8 6309 6534 6701 6794 6804 6723 6547 6276)
        (BT.of8 5915 5469 4950 4371 3747 3096 2439 1799) (BT.of8 1215 766 651 888 1208 1491 1702 1832)
        (BT.of8 1880 1854 1769 1653 1543 1492 1551 1736) (BT.of8 2028 2389 2785 3189 3584 3956 4295 4597)
        (BT.of8 4857 5075 5250 5385 5482 5542 5568 5561) (BT.of8 5523 5457 5366 5254 5130 5004 4889 4800)⟩))
        (BT.leaf (⟨2, 2, 3, 15732948384, 8102018278, 5223526008,
      BT.of8T
        (BT.of8 4859 4676 4522 4413 4364 4383 4475 4633) (BT.of8 4844 5089 5347 5595 5814 5984 6091 6122)
        (BT.of8 6068 5923 5686 5358 4945 4453 3895 3285) (BT.of8 2637 1972 1314 708 403 756 1237 1676)
        (BT.of8 2041 2324 2520 2631 2668 2644 2582 2515) (BT.of8 2480 2514 2643 2871 3181 3548 3944 4343)
        (BT.of8 4725 5076 5384 5640 5842 5986 6074 6109) (BT.of8 6094 6034 5935 5802 5641 5458 5262 5058)⟩)))))

private theorem check_cells_21_0 : cells_21_0.all (checkCell 64 3 1 43 200 intTree_21) = true := by decide

def cells_21_1 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 2, 2, 22859993412, 17684152168, 9428515478,
      BT.of8T
        (BT.of8 5472 5319 5181 5078 5027 5040 5121 5262) (BT.of8 5448 5659 5870 6060 6206 6290 6300 6225)
        (BT.of8 6059 5801 5452 5019 4509 3936 3313 2657) (BT.of8 1983 1312 666 175 581 1081 1516 1871)
        (BT.of8 2142 2327 2428 2453 2415 2332 2230 2139) (BT.of8 2097 2133 2262 2477 2759 3082 3425 3770)
        (BT.of8 4106 4424 4719 4987 5227 5437 5615 5762) (BT.of8 5874 5951 5990 5990 5950 5873 5762 5625)⟩))
      (BT.leaf (⟨2, 3, 1, 37382562951, 29565231964, 9827943612,
      BT.of8T
        (BT.of8 5393 5388 5448 5572 5751 5966 6195 6414) (BT.of8 6602 6738 6807 6796 6698 6508 6228 5862)
        (BT.of8 5416 4901 4331 3720 3083 2439 1805 1196) (BT.of8 633 172 379 744 1039 1253 1386 1439)
        (BT.of8 1422 1346 1229 1100 1002 990 1096 1308) (BT.of8 1591 1914 2255 2604 2952 3296 3634 3963)
        (BT.of8 4281 4586 4874 5140 5379 5584 5750 5872) (BT.of8 5945 5969 5946 5881 5784 5668 5551 5453)⟩)))
    (BT.node
      (BT.leaf (⟨2, 3, 0, 39693064914, 32767443731, 6153442139,
      BT.of8T
        (BT.of8 5747 5696 5709 5783 5905 6055 6211 6349) (BT.of8 6448 6492 6469 6370 6192 5935 5604 5206)
        (BT.of8 4752 4253 3725 3183 2643 2122 1637 1211) (BT.of8 872 665 620 683 771 835 859 839)
        (BT.of8 779 684 564 437 338 342 476 691) (BT.of8 954 1256 1593 1965 2369 2800 3252 3716)
        (BT.of8 4182 4638 5072 5471 5825 6122 6355 6518) (BT.of8 6609 6629 6583 6482 6339 6173 6004 5855)⟩))
      (BT.node
        (BT.leaf (⟨2, 2, 1, 18505742181, 19048861879, 4738574273,
      BT.of8T
        (BT.of8 6087 5898 5722 5580 5491 5465 5504 5597) (BT.of8 5729 5874 6010 6115 6167 6154 6063 5889)
        (BT.of8 5631 5290 4873 4389 3852 3274 2673 2070) (BT.of8 1487 969 625 666 962 1287 1569 1785)
        (BT.of8 1930 2004 2012 1962 1868 1747 1621 1519) (BT.of8 1473 1509 1636 1842 2110 2421 2762 3123)
        (BT.of8 3499 3884 4270 4652 5023 5374 5697 5982) (BT.of8 6221 6406 6532 6596 6596 6537 6424 6269)⟩))
        (BT.leaf (⟨2, 2, 0, 22309300419, 24583671643, 3208795456,
      BT.of8T
        (BT.of8 6386 6128 5889 5691 5550 5475 5463 5501) (BT.of8 5570 5648 5710 5738 5715 5631 5479 5259)
        (BT.of8 4972 4627 4231 3798 3342 2881 2434 2023) (BT.of8 1673 1413 1264 1224 1258 1324 1388 1430)
        (BT.of8 1443 1423 1374 1300 1207 1105 1003 920) (BT.of8 881 916 1046 1271 1577 1949 2376 2844)
        (BT.of8 3344 3862 4386 4901 5393 5849 6255 6600) (BT.of8 6875 7071 7185 7216 7168 7048 6866 6639)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨1, 0, 3, 5118821671, 13908899363, 1636570114,
      BT.of8T
        (BT.of8 7276 6921 6512 6068 5606 5150 4720 4336) (BT.of8 4018 3775 3611 3520 3486 3490 3516 3548)
        (BT.of8 3576 3594 3597 3583 3551 3499 3426 3329) (BT.of8 3204 3050 2863 2645 2396 2125 1842 1569)
        (BT.of8 1340 1207 1211 1347 1567 1819 2066 2287) (BT.of8 2467 2603 2695 2754 2798 2851 2943 3105)
        (BT.of8 3353 3692 4110 4588 5101 5624 6133 6607) (BT.of8 7026 7376 7643 7819 7899 7880 7766 7561)⟩))
      (BT.leaf (⟨2, 1, 5, 8639758893, 8576863255, 6140704900,
      BT.of8T
        (BT.of8 5923 5530 5129 4737 4372 4050 3786 3594) (BT.of8 3481 3448 3489 3591 3737 3910 4094 4274)
        (BT.of8 4434 4562 4646 4678 4647 4549 4379 4136) (BT.of8 3820 3435 2988 2488 1948 1381 813 341)
        (BT.of8 512 1009 1497 1938 2314 2619 2848 3003) (BT.of8 3093 3131 3142 3153 3200 3315 3517 3811)
        (BT.of8 4185 4615 5076 5540 5983 6386 6731 7005) (BT.of8 7200 7309 7332 7269 7125 6908 6627 6294)⟩)))
    (BT.node
      (BT.leaf (⟨3, 3, 9, 12257698090, 5729611733, 8144052459,
      BT.of8T
        (BT.of8 5375 5044 4721 4420 4155 3941 3790 3714) (BT.of8 3715 3791 3931 4119 4336 4563 4780 4970)
        (BT.of8 5118 5211 5236 5187 5056 4842 4545 4168) (BT.of8 3716 3200 2631 2022 1390 756 208 549)
        (BT.of8 1105 1618 2067 2442 2736 2947 3079 3143) (BT.of8 3153 3135 3118 3139 3229 3408 3678 4025)
        (BT.of8 4426 4853 5280 5686 6050 6360 6603 6774) (BT.of8 6868 6887 6831 6707 6523 6286 6008 5701)⟩))
      (BT.node
        (BT.leaf (⟨3, 3, 8, 11927320539, 5564128909, 6745312208,
      BT.of8T
        (BT.of8 5323 5052 4786 4536 4315 4138 4017 3965) (BT.of8 3987 4082 4239 4442 4670 4901 5116 5296)
        (BT.of8 5424 5486 5472 5375 5190 4917 4557 4116) (BT.of8 3604 3031 2412 1762 1100 461 311 873)
        (BT.of8 1426 1921 2343 2684 2939 3111 3204 3230) (BT.of8 3209 3166 3133 3144 3227 3398 3656 3984)
        (BT.of8 4357 4749 5137 5500 5823 6094 6305 6452) (BT.of8 6533 6548 6503 6402 6252 6061 5836 5587)⟩))
        (BT.leaf (⟨3, 2, 9, 8237361682, 6165098038, 6900435033,
      BT.of8T
        (BT.of8 5789 5485 5169 4853 4548 4268 4025 3835) (BT.of8 3708 3656 3680 3775 3928 4121 4334 4545)
        (BT.of8 4735 4888 4987 5021 4980 4858 4651 4359) (BT.of8 3985 3535 3018 2445 1831 1194 565 272)
        (BT.of8 802 1377 1910 2380 2776 3092 3325 3477) (BT.of8 3557 3577 3558 3527 3516 3554 3666 3862)
        (BT.of8 4138 4475 4851 5238 5615 5962 6262 6505) (BT.of8 6682 6788 6823 6789 6690 6532 6323 6072)⟩)))))

private theorem check_cells_21_1 : cells_21_1.all (checkCell 64 3 1 43 200 intTree_21) = true := by decide

def cells_21_2 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 2, 8, 8854886711, 5527369656, 6973899053,
      BT.of8T
        (BT.of8 5726 5487 5234 4976 4722 4483 4274 4109) (BT.of8 4002 3964 4000 4104 4264 4460 4671 4873)
        (BT.of8 5048 5175 5240 5232 5141 4962 4694 4339) (BT.of8 3902 3392 2818 2197 1543 878 276 532)
        (BT.of8 1134 1706 2218 2659 3019 3294 3483 3592) (BT.of8 3630 3613 3563 3508 3478 3503 3603 3786)
        (BT.of8 4043 4356 4700 5053 5393 5704 5973 6189) (BT.of8 6349 6449 6490 6475 6407 6292 6136 5945)⟩))
      (BT.leaf (⟨2, 0, 5, 4237174405, 10016620484, 4183005252,
      BT.of8T
        (BT.of8 6609 6315 5980 5615 5233 4846 4469 4113) (BT.of8 3794 3525 3319 3188 3136 3162 3254 3397)
        (BT.of8 3570 3754 3929 4080 4191 4249 4245 4170) (BT.of8 4019 3791 3485 3106 2661 2161 1624 1082)
        (BT.of8 639 645 1090 1622 2144 2623 3041 3388) (BT.of8 3659 3852 3972 4030 4040 4025 4013 4031)
        (BT.of8 4107 4258 4487 4785 5134 5508 5885 6241) (BT.of8 6557 6818 7012 7133 7176 7141 7031 6851)⟩)))
    (BT.node
      (BT.leaf (⟨3, 1, 9, 5197108464, 6731351837, 5574855741,
      BT.of8T
        (BT.of8 6120 5868 5590 5296 4995 4695 4407 4144) (BT.of8 3919 3746 3638 3604 3644 3751 3910 4098)
        (BT.of8 4296 4480 4632 4734 4774 4740 4625 4425) (BT.of8 4138 3769 3321 2805 2233 1620 990 426)
        (BT.of8 519 1093 1681 2228 2714 3128 3462 3712) (BT.of8 3879 3969 3995 3973 3926 3883 3872 3920)
        (BT.of8 4043 4244 4513 4831 5173 5517 5842 6130) (BT.of8 6370 6552 6671 6725 6714 6643 6515 6338)⟩))
      (BT.node
        (BT.leaf (⟨3, 1, 8, 5378658601, 5608597599, 6341137783,
      BT.of8T
        (BT.of8 6039 5855 5645 5415 5169 4917 4668 4433) (BT.of8 4228 4069 3969 3940 3983 4090 4245 4427)
        (BT.of8 4610 4774 4897 4963 4958 4872 4700 4439) (BT.of8 4090 3657 3151 2580 1960 1310 663 305)
        (BT.of8 813 1427 2010 2535 2990 3365 3655 3858) (BT.of8 3978 4023 4007 3948 3871 3803 3774 3806)
        (BT.of8 3914 4097 4345 4636 4948 5261 5557 5820) (BT.of8 6041 6214 6335 6403 6419 6387 6310 6193)⟩))
        (BT.leaf (⟨3, 0, 9, 3079408740, 7184027552, 5348706786,
      BT.of8T
        (BT.of8 6332 6150 5933 5689 5422 5141 4852 4564) (BT.of8 4287 4034 3819 3657 3561 3539 3590 3703)
        (BT.of8 3858 4033 4205 4351 4454 4497 4469 4360) (BT.of8 4166 3886 3521 3078 2565 1995 1387 779)
        (BT.of8 396 784 1389 1991 2551 3053 3482 3830) (BT.of8 4094 4273 4372 4400 4373 4311 4237 4181)
        (BT.of8 4169 4221 4346 4544 4798 5089 5394 5693) (BT.of8 5967 6203 6389 6521 6594 6609 6567 6473)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨3, 0, 8, 2911018605, 5798852684, 5470082749,
      BT.of8T
        (BT.of8 6231 6118 5971 5794 5588 5360 5114 4858) (BT.of8 4604 4364 4156 3996 3900 3875 3921 4026)
        (BT.of8 4170 4328 4477 4593 4657 4654 4574 4408) (BT.of8 4154 3811 3386 2884 2319 1704 1064 471)
        (BT.of8 503 1099 1725 2317 2854 3321 3708 4009) (BT.of8 4224 4352 4402 4385 4317 4219 4117 4038)
        (BT.of8 4007 4042 4151 4329 4561 4828 5109 5385) (BT.of8 5641 5866 6051 6193 6289 6338 6344 6307)⟩))
      (BT.leaf (⟨3, 3, 7, 13442152945, 7574647344, 8026596591,
      BT.of8T
        (BT.of8 5423 5209 4991 4780 4589 4434 4330 4289) (BT.of8 4319 4419 4578 4780 5001 5220 5416 5567)
        (BT.of8 5659 5678 5614 5460 5216 4882 4462 3964) (BT.of8 3400 2782 2127 1451 778 213 595 1174)
        (BT.of8 1705 2167 2550 2846 3056 3182 3232 3221) (BT.of8 3169 3102 3052 3053 3128 3291 3535 3841)
        (BT.of8 4186 4546 4899 5229 5523 5771 5969 6114) (BT.of8 6206 6246 6237 6185 6092 5965 5807 5625)⟩)))
    (BT.node
      (BT.leaf (⟨3, 3, 6, 12863731027, 9393241350, 6947586836,
      BT.of8T
        (BT.of8 5652 5479 5290 5100 4921 4772 4669 4626) (BT.of8 4653 4746 4896 5083 5285 5478 5641 5753)
        (BT.of8 5799 5766 5646 5434 5131 4740 4268 3723) (BT.of8 3120 2473 1799 1117 461 309 880 1435)
        (BT.of8 1927 2343 2675 2920 3079 3157 3164 3115) (BT.of8 3033 2944 2880 2871 2939 3093 3322 3609)
        (BT.of8 3930 4264 4593 4903 5186 5434 5643 5813) (BT.of8 5943 6033 6084 6099 6076 6019 5927 5804)⟩))
      (BT.node
        (BT.leaf (⟨3, 2, 7, 8987408014, 6506407955, 6843697072,
      BT.of8T
        (BT.of8 5814 5636 5437 5223 5003 4790 4597 4441) (BT.of8 4340 4304 4338 4439 4592 4778 4971 5151)
        (BT.of8 5294 5383 5403 5343 5195 4957 4629 4215) (BT.of8 3722 3161 2546 1891 1216 554 286 855)
        (BT.of8 1450 1994 2470 2868 3180 3405 3545 3607) (BT.of8 3602 3548 3468 3389 3343 3354 3443 3612)
        (BT.of8 3851 4140 4458 4783 5097 5385 5639 5851) (BT.of8 6017 6137 6211 6240 6227 6175 6087 5966)⟩))
        (BT.leaf (⟨3, 2, 6, 9203680720, 8624912041, 6359135196,
      BT.of8T
        (BT.of8 6034 5901 5735 5544 5337 5128 4935 4774) (BT.of8 4665 4621 4645 4733 4870 5033 5200 5345)
        (BT.of8 5448 5491 5459 5344 5139 4844 4461 3997) (BT.of8 3460 2864 2223 1556 888 325 579 1163)
        (BT.of8 1722 2222 2647 2991 3248 3419 3507 3521) (BT.of8 3475 3387 3279 3181 3119 3120 3198 3355)
        (BT.of8 3579 3850 4149 4458 4761 5047 5308 5541) (BT.of8 5740 5906 6036 6130 6188 6207 6188 6130)⟩)))))

private theorem check_cells_21_2 : cells_21_2.all (checkCell 64 3 1 43 200 intTree_21) = true := by decide

def cells_21_3 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 1, 2, 10557269854, 12271018750, 5214209991,
      BT.of8T
        (BT.of8 6333 6196 6020 5817 5603 5397 5220 5090) (BT.of8 5023 5024 5087 5197 5332 5467 5580 5647)
        (BT.of8 5652 5581 5427 5185 4857 4445 3958 3408) (BT.of8 2808 2175 1531 912 466 654 1149 1643)
        (BT.of8 2082 2449 2737 2942 3065 3111 3089 3012) (BT.of8 2899 2770 2653 2575 2561 2625 2770 2983)
        (BT.of8 3248 3546 3864 4189 4513 4828 5129 5413) (BT.of8 5673 5905 6104 6264 6379 6446 6461 6423)⟩))
      (BT.leaf (⟨3, 1, 7, 5539148499, 6145198272, 5883379944,
      BT.of8T
        (BT.of8 6109 5991 5839 5658 5451 5226 4994 4769) (BT.of8 4567 4406 4303 4268 4304 4401 4542 4703)
        (BT.of8 4862 4993 5077 5096 5040 4898 4667 4346) (BT.of8 3940 3454 2899 2289 1640 977 385 539)
        (BT.of8 1144 1745 2297 2783 3192 3517 3754 3904) (BT.of8 3974 3972 3915 3821 3716 3626 3580 3598)
        (BT.of8 3692 3860 4089 4359 4650 4944 5225 5481) (BT.of8 5706 5894 6043 6151 6220 6249 6239 6192)⟩)))
    (BT.node
      (BT.leaf (⟨3, 1, 6, 5702024166, 7910325215, 5584487377,
      BT.of8T
        (BT.of8 6314 6245 6132 5976 5784 5565 5331 5097) (BT.of8 4884 4710 4594 4545 4566 4645 4764 4899)
        (BT.of8 5023 5115 5153 5122 5012 4814 4528 4155) (BT.of8 3701 3174 2588 1958 1306 677 387 862)
        (BT.of8 1454 2016 2520 2953 3305 3571 3751 3847) (BT.of8 3866 3821 3726 3602 3474 3367 3308 3315)
        (BT.of8 3399 3555 3772 4031 4314 4605 4892 5166) (BT.of8 5419 5648 5849 6020 6156 6257 6318 6338)⟩))
      (BT.node
        (BT.leaf (⟨3, 0, 7, 3016506251, 5957836538, 5806752567,
      BT.of8T
        (BT.of8 6278 6234 6150 6026 5864 5667 5441 5196) (BT.of8 4943 4699 4483 4313 4207 4171 4205 4295)
        (BT.of8 4418 4550 4666 4743 4761 4708 4572 4349) (BT.of8 4037 3640 3162 2616 2014 1376 737 350)
        (BT.of8 805 1431 2038 2598 3092 3510 3844 4090) (BT.of8 4249 4325 4325 4264 4158 4030 3903 3804)
        (BT.of8 3757 3779 3875 4038 4256 4508 4777 5047) (BT.of8 5304 5541 5750 5928 6071 6179 6250 6283)⟩))
        (BT.leaf (⟨3, 0, 6, 3282761477, 7518175758, 5106830154,
      BT.of8T
        (BT.of8 6465 6474 6433 6340 6196 6006 5777 5521) (BT.of8 5253 4991 4756 4569 4446 4395 4411 4480)
        (BT.of8 4577 4677 4755 4788 4758 4653 4464 4188) (BT.of8 3827 3384 2870 2295 1679 1048 498 569)
        (BT.of8 1134 1734 2300 2809 3248 3606 3880 4067) (BT.of8 4169 4193 4148 4049 3912 3759 3614 3502)
        (BT.of8 3445 3459 3547 3705 3918 4169 4444 4728) (BT.of8 5011 5284 5541 5776 5985 6163 6305 6407)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 0, 2, 4883694972, 10968312735, 4095584169,
      BT.of8T
        (BT.of8 6866 6866 6800 6669 6480 6243 5970 5679) (BT.of8 5392 5130 4916 4766 4686 4674 4712 4777)
        (BT.of8 4844 4887 4884 4818 4679 4458 4155 3773) (BT.of8 3318 2801 2238 1650 1080 660 736 1191)
        (BT.of8 1708 2202 2643 3016 3312 3529 3665 3724) (BT.of8 3713 3641 3522 3371 3210 3058 2941 2879)
        (BT.of8 2888 2976 3138 3365 3641 3953 4289 4638) (BT.of8 4990 5336 5668 5976 6252 6487 6672 6800)⟩))
      (BT.leaf (⟨2, 1, 1, 10915693756, 16473063025, 3199726884,
      BT.of8T
        (BT.of8 6954 6771 6541 6278 6003 5739 5508 5331) (BT.of8 5218 5173 5186 5239 5309 5370 5401 5381)
        (BT.of8 5298 5143 4911 4604 4226 3786 3297 2774) (BT.of8 2240 1725 1282 1009 1016 1250 1566 1877)
        (BT.of8 2147 2360 2508 2591 2612 2577 2495 2379) (BT.of8 2244 2106 1988 1913 1904 1974 2129 2362)
        (BT.of8 2659 3009 3397 3814 4248 4689 5125 5545) (BT.of8 5936 6288 6589 6829 7002 7101 7125 7075)⟩)))
    (BT.node
      (BT.leaf (⟨2, 1, 0, 12075475996, 18958242795, 1735603023,
      BT.of8T
        (BT.of8 7261 6989 6671 6326 5977 5648 5362 5136) (BT.of8 4979 4891 4858 4861 4876 4880 4855 4785)
        (BT.of8 4663 4483 4248 3963 3637 3282 2916 2556) (BT.of8 2227 1952 1754 1649 1630 1673 1749 1831)
        (BT.of8 1901 1951 1976 1976 1955 1915 1861 1798) (BT.of8 1730 1665 1613 1591 1621 1726 1922 2209)
        (BT.of8 2580 3019 3509 4034 4575 5116 5639 6128) (BT.of8 6569 6947 7252 7474 7607 7650 7602 7469)⟩))
      (BT.node
        (BT.leaf (⟨2, 0, 1, 6135843335, 14705653840, 2462211653,
      BT.of8T
        (BT.of8 7507 7467 7343 7143 6877 6558 6205 5840) (BT.of8 5486 5167 4904 4710 4590 4534 4523 4532)
        (BT.of8 4535 4508 4434 4300 4100 3831 3498 3110) (BT.of8 2679 2225 1779 1393 1156 1159 1379 1700)
        (BT.of8 2041 2358 2631 2850 3008 3105 3145 3132) (BT.of8 3074 2979 2859 2725 2592 2476 2395 2369)
        (BT.of8 2415 2544 2757 3047 3404 3813 4257 4723) (BT.of8 5195 5656 6094 6492 6839 7122 7332 7462)⟩))
        (BT.leaf (⟨2, 0, 0, 5473138043, 15663378190, 1031850752,
      BT.of8T
        (BT.of8 7866 7727 7503 7201 6837 6429 5996 5562) (BT.of8 5150 4785 4484 4259 4109 4023 3979 3953)
        (BT.of8 3921 3866 3773 3637 3457 3236 2984 2714) (BT.of8 2444 2194 1989 1848 1785 1796 1864 1964)
        (BT.of8 2076 2183 2277 2354 2412 2454 2482 2498) (BT.of8 2503 2498 2485 2463 2439 2421 2422 2461)
        (BT.of8 2561 2739 3003 3352 3774 4251 4763 5290) (BT.of8 5810 6305 6758 7151 7473 7711 7858 7910)⟩)))))

private theorem check_cells_21_3 : cells_21_3.all (checkCell 64 3 1 43 200 intTree_21) = true := by decide

def cells_21 : BT SpecCell := BT.node (BT.node cells_21_0 cells_21_1) (BT.node cells_21_2 cells_21_3)

private theorem check_cells_21 : cells_21.all (checkCell 64 3 1 43 200 intTree_21) = true := by
  simp only [cells_21, BT.all, check_cells_21_0, check_cells_21_1, check_cells_21_2, check_cells_21_3, Bool.and_self]

private theorem check_cover_21 : checkCover 3 cells_21 = true := by decide

def intTree_23 : BT CellIv7 :=
  BT.of8T
    (BT.of4
      (⟨⟨106531403195, 106531403220⟩, ⟨27380338020, 27380338048⟩, ⟨-9718912609, -9718912595⟩, ⟨29584970527, 29584970555⟩, ⟨1442799561, 1442799582⟩, ⟨3866829132, 3866829136⟩, ⟨-1601693072, -1601693070⟩⟩)
      (⟨⟨89805407153, 89805407203⟩, ⟨13833781948, 13833781983⟩, ⟨-22664397056, -22664397021⟩, ⟨26780813234, 26780813283⟩, ⟨3941321370, 3941321405⟩, ⟨1601693070, 1601693072⟩, ⟨-3866829136, -3866829132⟩⟩)
      (⟨⟨61991092307, 61991092332⟩, ⟨-2861133730, -2861133702⟩, ⟨-21576867081, -21576867046⟩, ⟨21534080526, 21534080568⟩, ⟨5343974174, 5343974216⟩, ⟨-1601693072, -1601693070⟩, ⟨-3866829136, -3866829132⟩⟩)
      (⟨⟨32463573114, 32463573188⟩, ⟨-10900452444, -10900452416⟩, ⟨-10458462483, -10458462455⟩, ⟨14515398954, 14515398982⟩, ⟨5127857252, 5127857301⟩, ⟨-3866829136, -3866829132⟩, ⟨-1601693072, -1601693070⟩⟩))
    (BT.of4
      (⟨⟨11175418181, 11175418230⟩, ⟨-7104392736, -7104392715⟩, ⟨-834672251, -834672216⟩, ⟨6607267366, 6607267394⟩, ⟨3047456209, 3047456258⟩, ⟨-3866829136, -3866829132⟩, ⟨1601693070, 1601693072⟩⟩)
      (⟨⟨5302029432, 5302029482⟩, ⟨860066809, 860066844⟩, ⟨-1259694079, -1259694044⟩, ⟨-1223146435, -1223146400⟩, ⟨-817280331, -817280289⟩, ⟨-1601693072, -1601693070⟩, ⟨3866829132, 3866829136⟩⟩)
      (⟨⟨16823095877, 16823095927⟩, ⟨1947596784, 1947596819⟩, ⟨-9712954202, -9712954174⟩, ⟨-8062149186, -8062149144⟩, ⟨-6064013046, -6064012997⟩, ⟨1601693070, 1601693072⟩, ⟨3866829132, 3866829136⟩⟩)
      (⟨⟨41855317928, 41855317953⟩, ⟨-7843942603, -7843942582⟩, ⟨-15645213381, -15645213360⟩, ⟨-13177924249, -13177924221⟩, ⟨-12022115357, -12022115336⟩, ⟨3866829132, 3866829136⟩, ⟨1601693070, 1601693072⟩⟩))
    (BT.of4
      (⟨⟨71961315391, 71961315416⟩, ⟨-21454037276, -21454037255⟩, ⟨-9817482850, -9817482829⟩, ⟨-16120055637, -16120055609⟩, ⟨-17849845888, -17849845867⟩, ⟨3866829132, 3866829136⟩, ⟨-1601693072, -1601693070⟩⟩)
      (⟨⟨96993537417, 96993537467⟩, ⟨-26785224830, -26785224795⟩, ⟨6883018254, 6883018289⟩, ⟨-16775478867, -16775478825⟩, ⟨-22659985502, -22659985460⟩, ⟨1601693070, 1601693072⟩, ⟨-3866829136, -3866829132⟩⟩)
      (⟨⟨108514603862, 108514603912⟩, ⟨-17456039300, -17456039272⟩, ⟨23577933932, 23577933967⟩, ⟨-15372826063, -15372826021⟩, ⟨-25654908342, -25654908300⟩, ⟨-1601693072, -1601693070⟩, ⟨-3866829136, -3866829132⟩⟩)
      (⟨⟨102641215114, 102641215163⟩, ⟨1276662184, 1276662205⟩, ⟨28463307607, 28463307642⟩, ⟨-12434997939, -12434997897⟩, ⟨-26250523649, -26250523614⟩, ⟨-3866829136, -3866829132⟩, ⟨-1601693072, -1601693070⟩⟩))
    (BT.of4
      (⟨⟨81353060156, 81353060205⟩, ⟨16728182947, 16728182975⟩, ⟨18839517375, 18839517403⟩, ⟨-8687668451, -8687668409⟩, ⟨-24170122592, -24170122557⟩, ⟨-3866829136, -3866829132⟩, ⟨1601693070, 1601693072⟩⟩)
      (⟨⟨51825541012, 51825541037⟩, ⟨19457106158, 19457106193⟩, ⟨3260760930, 3260760965⟩, ⟨-4938108105, -4938108070⟩, ⟨-19493653837, -19493653795⟩, ⟨-1601693072, -1601693070⟩, ⟨3866829132, 3866829136⟩⟩)
      (⟨⟨24011226141, 24011226191⟩, ⟨11003846028, 11003846063⟩, ⟨-6068424593, -6068424565⟩, ⟨-1943185272, -1943185223⟩, ⟨-12654651093, -12654651051⟩, ⟨1601693070, 1601693072⟩, ⟨3866829132, 3866829136⟩⟩)
      (⟨⟨7285230124, 7285230149⟩, ⟨1917641810, 1917641838⟩, ⟨-3891182078, -3891182064⟩, ⟨-286990697, -286990669⟩, ⟨-4384930970, -4384930949⟩, ⟨3866829132, 3866829136⟩, ⟨1601693070, 1601693072⟩⟩))
    (BT.of4
      (⟨⟨7285230124, 7285230149⟩, ⟨1917641810, 1917641838⟩, ⟨3891182064, 3891182078⟩, ⟨-286990697, -286990669⟩, ⟨4384930949, 4384930970⟩, ⟨3866829132, 3866829136⟩, ⟨-1601693072, -1601693070⟩⟩)
      (⟨⟨24011226141, 24011226191⟩, ⟨11003846028, 11003846063⟩, ⟨6068424558, 6068424593⟩, ⟨-1943185272, -1943185223⟩, ⟨12654651051, 12654651086⟩, ⟨1601693070, 1601693072⟩, ⟨-3866829136, -3866829132⟩⟩)
      (⟨⟨51825541012, 51825541037⟩, ⟨19457106158, 19457106186⟩, ⟨-3260760965, -3260760930⟩, ⟨-4938108105, -4938108063⟩, ⟨19493653795, 19493653837⟩, ⟨-1601693072, -1601693070⟩, ⟨-3866829136, -3866829132⟩⟩)
      (⟨⟨81353060156, 81353060230⟩, ⟨16728182947, 16728182975⟩, ⟨-18839517403, -18839517375⟩, ⟨-8687668451, -8687668423⟩, ⟨24170122557, 24170122606⟩, ⟨-3866829136, -3866829132⟩, ⟨-1601693072, -1601693070⟩⟩))
    (BT.of4
      (⟨⟨102641215114, 102641215163⟩, ⟨1276662184, 1276662205⟩, ⟨-28463307642, -28463307607⟩, ⟨-12434997925, -12434997897⟩, ⟨26250523600, 26250523649⟩, ⟨-3866829136, -3866829132⟩, ⟨1601693070, 1601693072⟩⟩)
      (⟨⟨108514603862, 108514603912⟩, ⟨-17456039307, -17456039272⟩, ⟨-23577933967, -23577933932⟩, ⟨-15372826056, -15372826021⟩, ⟨25654908300, 25654908342⟩, ⟨-1601693072, -1601693070⟩, ⟨3866829132, 3866829136⟩⟩)
      (⟨⟨96993537417, 96993537467⟩, ⟨-26785224830, -26785224795⟩, ⟨-6883018282, -6883018254⟩, ⟨-16775478867, -16775478825⟩, ⟨22659985460, 22659985509⟩, ⟨1601693070, 1601693072⟩, ⟨3866829132, 3866829136⟩⟩)
      (⟨⟨71961315391, 71961315416⟩, ⟨-21454037276, -21454037255⟩, ⟨9817482829, 9817482850⟩, ⟨-16120055637, -16120055609⟩, ⟨17849845867, 17849845888⟩, ⟨3866829132, 3866829136⟩, ⟨1601693070, 1601693072⟩⟩))
    (BT.of4
      (⟨⟨41855317928, 41855317953⟩, ⟨-7843942603, -7843942582⟩, ⟨15645213360, 15645213381⟩, ⟨-13177924249, -13177924221⟩, ⟨12022115336, 12022115357⟩, ⟨3866829132, 3866829136⟩, ⟨-1601693072, -1601693070⟩⟩)
      (⟨⟨16823095877, 16823095927⟩, ⟨1947596784, 1947596819⟩, ⟨9712954174, 9712954209⟩, ⟨-8062149186, -8062149144⟩, ⟨6064013004, 6064013046⟩, ⟨1601693070, 1601693072⟩, ⟨-3866829136, -3866829132⟩⟩)
      (⟨⟨5302029432, 5302029482⟩, ⟨860066816, 860066844⟩, ⟨1259694044, 1259694079⟩, ⟨-1223146442, -1223146400⟩, ⟨817280289, 817280331⟩, ⟨-1601693072, -1601693070⟩, ⟨-3866829136, -3866829132⟩⟩)
      (⟨⟨11175418181, 11175418230⟩, ⟨-7104392736, -7104392715⟩, ⟨834672216, 834672251⟩, ⟨6607267366, 6607267408⟩, ⟨-3047456244, -3047456209⟩, ⟨-3866829136, -3866829132⟩, ⟨-1601693072, -1601693070⟩⟩))
    (BT.of4
      (⟨⟨32463573139, 32463573188⟩, ⟨-10900452444, -10900452416⟩, ⟨10458462455, 10458462483⟩, ⟨14515398940, 14515398982⟩, ⟨-5127857301, -5127857266⟩, ⟨-3866829136, -3866829132⟩, ⟨1601693070, 1601693072⟩⟩)
      (⟨⟨61991092307, 61991092332⟩, ⟨-2861133730, -2861133695⟩, ⟨21576867046, 21576867081⟩, ⟨21534080526, 21534080561⟩, ⟨-5343974216, -5343974174⟩, ⟨-1601693072, -1601693070⟩, ⟨3866829132, 3866829136⟩⟩)
      (⟨⟨89805407153, 89805407203⟩, ⟨13833781948, 13833781983⟩, ⟨22664397021, 22664397049⟩, ⟨26780813234, 26780813283⟩, ⟨-3941321412, -3941321370⟩, ⟨1601693070, 1601693072⟩, ⟨3866829132, 3866829136⟩⟩)
      (⟨⟨106531403195, 106531403220⟩, ⟨27380338020, 27380338048⟩, ⟨9718912595, 9718912609⟩, ⟨29584970527, 29584970555⟩, ⟨-1442799582, -1442799561⟩, ⟨3866829132, 3866829136⟩, ⟨1601693070, 1601693072⟩⟩))

private theorem check_intTree_23 : intTree_23 = buildIntTree 2 3 7 2 1 1 32 5 0 := by decide

def cells_23_0 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 3, 7, 7712745149, 7147227903, 4136609007,
      BT.of4T
        (BT.of8 6839 6473 5942 5007 3495 1497 1460 3840) (BT.of8 5953 7348 7807 7311 6034 4294 2457 855)
        (BT.of8 745 1921 3214 4592 5826 6588 6593 5707) (BT.of8 4005 1853 1548 3687 5534 6701 7168 7124)⟩))
      (BT.node
        (BT.leaf (⟨2, 3, 6, 7934391696, 8467399970, 2632898166,
      BT.of4T
        (BT.of8 6325 5971 5440 4486 2954 1123 2153 4593) (BT.of8 6712 8088 8505 7950 6606 4807 2943 1382)
        (BT.of8 760 1576 2778 4145 5423 6270 6397 5669) (BT.of8 4170 2330 1885 3563 5216 6272 6676 6607)⟩))
        (BT.leaf (⟨2, 2, 7, 6718948996, 6906241467, 2054928270,
      BT.of4T
        (BT.of8 7157 6215 5259 4317 3195 1787 1291 3144) (BT.of8 5249 6922 7810 7739 6736 5022 2962 1135)
        (BT.of8 1421 2634 3594 4416 5205 5841 6039 5540) (BT.of8 4243 2306 1200 3311 5524 7119 7879 7820)⟩))))
    (BT.node
      (BT.leaf (⟨2, 2, 6, 6313992365, 7128991229, 2208207942,
      BT.of4T
        (BT.of8 6588 5651 4731 3839 2789 1629 1932 3896) (BT.of8 6010 7676 8534 8408 7325 5506 3311 1188)
        (BT.of8 993 2301 3278 4081 4859 5520 5787 5404) (BT.of8 4278 2622 1742 3334 5306 6748 7404 7280)⟩))
      (BT.node
        (BT.leaf (⟨1, 1, 2, 6815480746, 5000790207, 1668579999,
      BT.of4T
        (BT.of8 5284 4635 3957 3089 1829 801 2616 4947) (BT.of8 7019 8428 8908 8380 6975 5004 2927 1507)
        (BT.of8 1854 2798 3696 4671 5719 6582 6927 6519) (BT.of8 5325 3585 2130 2719 4279 5457 5950 5812)⟩))
        (BT.leaf (⟨2, 3, 3, 5254598871, 6709650992, 1280589853,
      BT.of4T
        (BT.of8 5042 4664 4147 3288 2003 1228 2898 5040) (BT.of8 6822 7864 7971 7155 5628 3775 2166 1737)
        (BT.of8 2443 3371 4476 5794 7099 8017 8214 7510) (BT.of8 5938 3745 1500 1795 3565 4794 5332 5327)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 3, 2, 6973236174, 6828647788, 663371840,
      BT.of4T
        (BT.of8 5674 5292 4787 3970 2739 1577 2428 4365) (BT.of8 6077 7100 7221 6437 4944 3096 1438 1356)
        (BT.of8 2438 3546 4759 6122 7412 8268 8367 7539) (BT.of8 5824 3468 1045 2030 4016 5343 5936 5955)⟩))
      (BT.node
        (BT.leaf (⟨2, 2, 3, 7081706441, 6994073610, 3785403382,
      BT.of4T
        (BT.of8 5466 4537 3539 2546 1418 595 2225 4293) (BT.of8 6218 7608 8159 7729 6375 4350 2108 1210)
        (BT.of8 2726 4089 5060 5839 6599 7272 7582 7240) (BT.of8 6102 4244 2068 1642 3550 5162 6011 6056)⟩))
        (BT.leaf (⟨2, 2, 2, 7117727533, 7344081708, 2621287343,
      BT.of4T
        (BT.of8 6140 5222 4220 3222 2108 946 1698 3624) (BT.of8 5487 6847 7399 6995 5688 3717 1502 1158)
        (BT.of8 2909 4286 5271 6078 6858 7519 7776 7342) (BT.of8 6078 4057 1637 1594 3869 5637 6587 6695)⟩))))
    (BT.node
      (BT.leaf (⟨2, 3, 1, 9042390238, 9551624486, 1931495828,
      BT.of4T
        (BT.of8 6422 6041 5531 4689 3368 1762 1738 3647) (BT.of8 5449 6586 6831 6170 4779 2980 1173 826)
        (BT.of8 2086 3290 4570 5953 7211 7996 8001 7074) (BT.of8 5266 2846 810 2744 4775 6106 6692 6705)⟩))
      (BT.node
        (BT.leaf (⟨2, 3, 0, 9709432782, 9392803389, 4887735260,
      BT.of4T
        (BT.of8 6876 6500 5977 5084 3647 1733 1209 3394) (BT.of8 5392 6698 7093 6560 5273 3542 1738 473)
        (BT.of8 1455 2673 3973 5352 6581 7321 7282 6324) (BT.of8 4508 2130 1094 3384 5367 6637 7174 7161)⟩))
        (BT.leaf (⟨2, 2, 1, 8386889964, 9179465637, 2178618896,
      BT.of4T
        (BT.of8 6869 5944 4943 3944 2802 1396 1031 2905) (BT.of8 4827 6278 6943 6671 5506 3681 1619 1113)
        (BT.of8 2703 4023 4997 5818 6607 7249 7452 6940) (BT.of8 5585 3477 1091 2212 4604 6399 7347 7441)⟩)))))

private theorem check_cells_23_0 : cells_23_0.all (checkCell 32 7 2 29 200 intTree_23) = true := by decide

def cells_23_1 : BT SpecCell :=
  BT.node
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 2, 0, 9449419567, 10064330540, 2092601168,
      BT.of4T
        (BT.of8 7265 6327 5339 4356 3200 1704 748 2663) (BT.of8 4717 6312 7127 7003 5976 4274 2306 1103)
        (BT.of8 2153 3384 4337 5160 5950 6577 6753 6209) (BT.of8 4832 2734 822 2895 5257 6984 7856 7882)⟩))
      (BT.leaf (⟨1, 0, 3, 4743103447, 7117786021, 1784301827,
      BT.of4T
        (BT.of8 7996 6681 4935 3229 2123 2001 2534 3482) (BT.of8 4800 6225 7357 7835 7446 6181 4258 2200)
        (BT.of8 1738 3193 4430 5062 5182 5031 4785 4386) (BT.of8 3608 2285 833 2361 4710 6759 8109 8531)⟩)))
    (BT.node
      (BT.leaf (⟨1, 0, 2, 7120401246, 7345197205, 1008564456,
      BT.of4T
        (BT.of8 6588 5296 3566 1848 1101 1938 3030 4272) (BT.of8 5709 7131 8173 8493 7888 6356 4107 1575)
        (BT.of8 1468 3540 5042 5822 6008 5863 5603 5226) (BT.of8 4543 3404 2012 1941 3699 5518 6751 7124)⟩))
      (BT.node
        (BT.leaf (⟨2, 1, 3, 9384758650, 9212111853, 3964163425,
      BT.of4T
        (BT.of8 6211 5051 3544 2022 730 813 2142 3761) (BT.of8 5474 6952 7836 7854 6903 5085 2704 810)
        (BT.of8 2657 4544 5796 6446 6713 6831 6847 6579) (BT.of8 5778 4325 2374 1287 3126 5062 6325 6704)⟩))
        (BT.leaf (⟨2, 1, 2, 8592025771, 7972110368, 6341191088,
      BT.of4T
        (BT.of8 6889 5767 4276 2747 1383 382 1444 3047) (BT.of8 4739 6196 7072 7103 6190 4438 2165 985)
        (BT.of8 3024 4832 6017 6630 6891 7018 7030 6724) (BT.of8 5843 4267 2116 1031 3329 5450 6843 7316)⟩)))))
  (BT.node
    (BT.node
      (BT.leaf (⟨2, 0, 3, 10412244733, 10725052565, 3662769090,
      BT.of4T
        (BT.of8 6815 5802 4157 2244 667 1500 2744 3880) (BT.of8 5054 6228 7146 7476 6972 5567 3408 1032)
        (BT.of8 2252 4564 6271 7181 7352 7018 6471 5860) (BT.of8 5096 3962 2353 843 2425 4530 6147 6952)⟩))
      (BT.node
        (BT.leaf (⟨2, 0, 2, 8676192056, 8627491460, 3489948973,
      BT.of4T
        (BT.of8 7467 6516 4904 2988 1178 825 1992 3124) (BT.of8 4298 5469 6382 6715 6232 4876 2817 971)
        (BT.of8 2756 4959 6557 7377 7486 7127 6584 5986) (BT.of8 5212 4031 2331 744 2599 4852 6599 7515)⟩))
        (BT.leaf (⟨2, 1, 1, 9395672737, 9832518040, 3390991914,
      BT.of4T
        (BT.of8 7616 6461 4946 3416 2066 875 838 2375) (BT.of8 4088 5600 6561 6705 5935 4358 2342 1387)
        (BT.of8 3007 4647 5741 6309 6562 6695 6704 6365) (BT.of8 5427 3779 1597 1537 4032 6199 7606 8070)⟩))))
    (BT.node
      (BT.leaf (⟨2, 1, 0, 7465527048, 7841470734, 751505048,
      BT.of4T
        (BT.of8 8002 6783 5243 3746 2494 1468 1120 2313) (BT.of8 4012 5599 6677 6960 6339 4914 3040 1719)
        (BT.of8 2610 4053 5074 5615 5862 5998 6004 5653) (BT.of8 4695 3037 991 2190 4718 6834 8164 8540)⟩))
      (BT.node
        (BT.leaf (⟨2, 0, 1, 7644589966, 8279073759, 4535755451,
      BT.of4T
        (BT.of8 8207 7211 5538 3551 1639 494 1466 2560) (BT.of8 3712 4892 5847 6258 5890 4692 2881 1527)
        (BT.of8 2923 4888 6338 7059 7110 6732 6199 5620) (BT.of8 4851 3657 1986 1190 3297 5587 7358 8277)⟩))
        (BT.leaf (⟨2, 0, 0, 6949972199, 6034705431, 1194096379,
      BT.of4T
        (BT.of8 8628 7530 5767 3731 1893 1094 1771 2705) (BT.of8 3770 4936 5941 6449 6212 5171 3534 2102)
        (BT.of8 2715 4377 5703 6363 6388 6003 5476 4907) (BT.of8 4145 2960 1392 1672 3978 6249 7961 8797)⟩)))))

private theorem check_cells_23_1 : cells_23_1.all (checkCell 32 7 2 29 200 intTree_23) = true := by decide

def cells_23 : BT SpecCell := BT.node cells_23_0 cells_23_1

private theorem check_cells_23 : cells_23.all (checkCell 32 7 2 29 200 intTree_23) = true := by
  simp only [cells_23, BT.all, check_cells_23_0, check_cells_23_1, Bool.and_self]

private theorem check_cover_23 : checkCover 2 cells_23 = true := by decide

/-! ### 6. Unified Non-Equal Step Product Bound (Lemma 3) -/

theorem bound_1_2 {c : ℤ → ℂ} (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c 2 = 1) : ‖c (-1) * c 1‖ ≤ Erdos513.Mgt := by
  simpa [Erdos513.Mgt] using pair_bound_of_cert (p := 1) (q := 2) (M := 64) (dM := 6) (sMax := 4)
    (uN := 7) (uD := 2) (wN := 23) (wD := 20) (tN := 29) (tD := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    check_intTree_12 check_cells_12 check_cover_12 hdual hc0 hcq

theorem bound_1_3 {c : ℤ → ℂ} (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c 3 = 1) : ‖c (-1) * c 1‖ ≤ Erdos513.Mgt := by
  simpa [Erdos513.Mgt] using pair_bound_of_cert (p := 1) (q := 3) (M := 32) (dM := 5) (sMax := 2)
    (uN := 7) (uD := 2) (wN := 1) (wD := 1) (tN := 29) (tD := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    check_intTree_13 check_cells_13 check_cover_13 hdual hc0 hcq

theorem bound_1_4 {c : ℤ → ℂ} (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c 4 = 1) : ‖c (-1) * c 1‖ ≤ Erdos513.Mgt := by
  simpa [Erdos513.Mgt] using pair_bound_of_cert (p := 1) (q := 4) (M := 32) (dM := 5) (sMax := 1)
    (uN := 7) (uD := 2) (wN := 1) (wD := 1) (tN := 29) (tD := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    check_intTree_14 check_cells_14 check_cover_14 hdual hc0 hcq

theorem bound_2_1 {c : ℤ → ℂ} (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c 1 = 1) : ‖c (-2) * c 2‖ ≤ Erdos513.Mneq := by
  simpa [Erdos513.Mneq] using pair_bound_of_cert (p := 2) (q := 1) (M := 64) (dM := 6) (sMax := 3)
    (uN := 3) (uD := 1) (wN := 23) (wD := 20) (tN := 43) (tD := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    check_intTree_21 check_cells_21 check_cover_21 hdual hc0 hcq

theorem bound_2_3 {c : ℤ → ℂ} (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c 3 = 1) : ‖c (-2) * c 2‖ ≤ Erdos513.Mgt := by
  simpa [Erdos513.Mgt] using pair_bound_of_cert (p := 2) (q := 3) (M := 32) (dM := 5) (sMax := 2)
    (uN := 7) (uD := 2) (wN := 1) (wD := 1) (tN := 29) (tD := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    check_intTree_23 check_cells_23 check_cover_23 hdual hc0 hcq

/-- Unified Lemma 3 (coprime case): for ALL coprime $p, q \ge 1$ with $p \ne q$,
$\|c(-p) c(p)\| \le M_> = 29/200$ when $p < q$, and $\le M_{\ne} = 43/200$ when $p > q$. -/
theorem non_equal_step_bound {c : ℤ → ℂ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hcop : Nat.Coprime p q)
    (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c (q : ℤ) = 1) :
    ‖c (-(p : ℤ)) * c (p : ℤ)‖ ≤ if p < q then Erdos513.Mgt else Erdos513.Mneq := by
  by_cases h12 : (p, q) = (1, 2)
  · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩; simpa using bound_1_2 hdual hc0 hcq
  by_cases h13 : (p, q) = (1, 3)
  · rcases Prod.mk.inj h13 with ⟨rfl, rfl⟩; simpa using bound_1_3 hdual hc0 hcq
  by_cases h14 : (p, q) = (1, 4)
  · rcases Prod.mk.inj h14 with ⟨rfl, rfl⟩; simpa using bound_1_4 hdual hc0 hcq
  by_cases h21 : (p, q) = (2, 1)
  · rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩; simpa using bound_2_1 hdual hc0 hcq
  by_cases h23 : (p, q) = (2, 3)
  · rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; simpa using bound_2_3 hdual hc0 hcq
  exact bound_of_non_special hp hq hpq hcop ⟨h12, h13, h14, h21, h23⟩ hdual hc0 hcq

/-- General Lemma 3 (no coprimality assumption): reduces to coprime $(p/d, q/d)$ via
sublattice scaling `HasDualBound.scale`. -/
theorem non_equal_step_bound_general {c : ℤ → ℂ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hdual : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hcq : c (q : ℤ) = 1) :
    ‖c (-(p : ℤ)) * c (p : ℤ)‖ ≤ if p < q then Erdos513.Mgt else Erdos513.Mneq := by
  let d : ℕ := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hd_q : d ∣ q := Nat.gcd_dvd_right p q
  let p' : ℕ := p / d
  let q' : ℕ := q / d
  have hp_eq : p' * d = p := Nat.div_mul_cancel hd_p
  have hq_eq : q' * d = q := Nat.div_mul_cancel hd_q
  have hp'_pos : 0 < p' := Nat.div_pos (Nat.le_of_dvd hp hd_p) hd_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hd_q) hd_pos
  have hpq' : p' ≠ q' := by
    intro h; apply hpq; rw [← hp_eq, ← hq_eq, h]
  have hcop' : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hlt_iff : p' < q' ↔ p < q := by
    constructor
    · intro h; rw [← hp_eq, ← hq_eq]; exact Nat.mul_lt_mul_of_pos_right h hd_pos
    · intro h; rw [← hp_eq, ← hq_eq] at h; exact Nat.lt_of_mul_lt_mul_right h
  let c' : ℤ → ℂ := fun j => c (j * (d : ℤ))
  have hc'_dual : JumpRadii.HasDualBound Erdos513.gamma0 c' := hdual.scale hd_pos
  have hc'_0 : c' 0 = 1 := by simp [c', hc0]
  have hc'_q : c' (q' : ℤ) = 1 := by
    dsimp [c']
    have : (q' : ℤ) * (d : ℤ) = (q : ℤ) := by exact_mod_cast hq_eq
    rw [this, hcq]
  have hres := non_equal_step_bound hp'_pos hq'_pos hpq' hcop' hc'_dual hc'_0 hc'_q
  have heq1 : c' (-(p' : ℤ)) = c (-(p : ℤ)) := by
    dsimp [c']
    have : -(p' : ℤ) * (d : ℤ) = -(p : ℤ) := by
      have : (p' : ℤ) * (d : ℤ) = (p : ℤ) := by exact_mod_cast hp_eq
      linarith
    rw [this]
  have heq2 : c' (p' : ℤ) = c (p : ℤ) := by
    dsimp [c']
    have : (p' : ℤ) * (d : ℤ) = (p : ℤ) := by exact_mod_cast hp_eq
    rw [this]
  rw [heq1, heq2] at hres
  simpa [hlt_iff] using hres

end Erdos513.SpecialPairsCert
