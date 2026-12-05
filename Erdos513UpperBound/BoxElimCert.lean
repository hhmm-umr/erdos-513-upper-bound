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
public import Erdos513UpperBound.Defs
public import Erdos513UpperBound.JumpRadii
public import Erdos513UpperBound.TrigBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dyadic Box Elimination Certificate for Equal-Step Runs (Lemma 5)

Eliminates ALL equal-step runs of length $L \ge 2$ (both finite runs bounded by
$\|b_{k_0}(-1)\| \le M_{\ne} = 43/200$ and $\|b_{k_0+L-1}(2)\| \le M_> = 29/200$, and
infinite constant-step runs) in 11 pure-kernel rounds over a 228-box dyadic quadtree cover
of the Parseval disc $\{z \in \mathbb{C} : \|z\|^2 \le 578/961\}$.

Uses pure integer arithmetic at scale $S_B = 10^9$, fan-triangulated convex hulls
(4–12 vertices per round), and precomputed depth-8 `BinTree` tables for $O(\log K)$ kernel
verification with zero floating-point arithmetic.
-/

@[expose] public section

open Erdos513.TrigBounds Erdos513.AmGmL1

namespace Erdos513.BoxElimCert

/-! ### 1. Integer Scaling, Box Geometry, and Linear / Bilinear Lower Bounds -/

/-- Fixed-point integer scale $S_B = 10^9$ for box-elimination inequalities. -/
def SB : ℤ := 1000000000

lemma SB_pos : (0 : ℤ) < SB := by decide
lemma SB_posR : (0 : ℝ) < (SB : ℝ) := by unfold SB; norm_num

/-- Flat 11-element array (depth 0) for `P6` lower-bound tables. -/
structure Arr11 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α
  v10 : α
  deriving DecidableEq

def Arr11.zero : Arr11 ℤ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Arr11.get {α : Type} (a : Arr11 α) : Fin 11 → α
  | ⟨0, _⟩ => a.v0
  | ⟨1, _⟩ => a.v1
  | ⟨2, _⟩ => a.v2
  | ⟨3, _⟩ => a.v3
  | ⟨4, _⟩ => a.v4
  | ⟨5, _⟩ => a.v5
  | ⟨6, _⟩ => a.v6
  | ⟨7, _⟩ => a.v7
  | ⟨8, _⟩ => a.v8
  | ⟨9, _⟩ => a.v9
  | ⟨10, _⟩ => a.v10

def Arr11.mkBy {α : Type} (f : Fin 11 → α) : Arr11 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10⟩

lemma Arr11.get_mkBy {α : Type} (f : Fin 11 → α) (m : Fin 11) :
    (Arr11.mkBy f).get m = f m := by
  fin_cases m <;> rfl

/-- Balanced binary universal quantifier over $[base, base + 2^d)$ (recursion depth $d$). -/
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

/-- Helper to build a depth-8 `BinTree` from 4 depth-6 trees. -/
def BinTree.of4T {α : Type} (t0 t1 t2 t3 : BinTree α) : BinTree α :=
  .node (.node t0 t1) (.node t2 t3)

/-- Polymorphic depth-bounded lookup in a `BinTree`. -/
def btGet {α : Type} (dflt : α) : BinTree α → ℕ → ℕ → α
  | .leaf v, _, _ => v
  | .node l r, d + 1, idx =>
      if idx < 2 ^ d then btGet dflt l d idx else btGet dflt r d (idx - 2 ^ d)
  | .node _ _, 0, _ => dflt

private lemma allPow2_succ {d base : ℕ} {f : ℕ → Bool}
    (hl : allPow2 d base f = true) (hr : allPow2 d (base + 2 ^ d) f = true) :
    allPow2 (d + 1) base f = true := by
  change (allPow2 d base f && allPow2 d (base + 2 ^ d) f) = true
  rw [hl, hr]; rfl

private lemma allPow2_8_of_6 {f : ℕ → Bool}
    (h0 : allPow2 6 0 f = true) (h1 : allPow2 6 64 f = true)
    (h2 : allPow2 6 128 f = true) (h3 : allPow2 6 192 f = true) :
    allPow2 8 0 f = true :=
  allPow2_succ (allPow2_succ h0 h1) (allPow2_succ h2 h3)

private lemma allPow2_8_of_5 {f : ℕ → Bool}
    (h0 : allPow2 5 0 f = true) (h1 : allPow2 5 32 f = true)
    (h2 : allPow2 5 64 f = true) (h3 : allPow2 5 96 f = true)
    (h4 : allPow2 5 128 f = true) (h5 : allPow2 5 160 f = true)
    (h6 : allPow2 5 192 f = true) (h7 : allPow2 5 224 f = true) :
    allPow2 8 0 f = true :=
  allPow2_8_of_6 (allPow2_succ h0 h1) (allPow2_succ h2 h3)
                 (allPow2_succ h4 h5) (allPow2_succ h6 h7)

/-- A dyadic rectangle $[x_0/32, x_1/32] \times [y_0/32, y_1/32] \subset [-1, 1]^2$. -/
structure Box32 where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  deriving DecidableEq

/-- A grid point $(x/32, y/32) \in \mathbb{C}$. -/
abbrev Pt32 := ℤ × ℤ

def Box32.mem (b : Box32) (z : ℂ) : Prop :=
  (b.x0 : ℝ) / 32 ≤ z.re ∧ z.re ≤ (b.x1 : ℝ) / 32 ∧
  (b.y0 : ℝ) / 32 ≤ z.im ∧ z.im ≤ (b.y1 : ℝ) / 32

def sqLo (a b : ℤ) : ℤ := if a ≤ 0 ∧ 0 ≤ b then 0 else min (a * a) (b * b)
def sqHi (a b : ℤ) : ℤ := max (a * a) (b * b)

def Box32.u0 (b : Box32) : ℤ := sqLo b.x0 b.x1 - sqHi b.y0 b.y1
def Box32.u1 (b : Box32) : ℤ := sqHi b.x0 b.x1 - sqLo b.y0 b.y1

def Box32.v0 (b : Box32) : ℤ :=
  min (min (2 * b.x0 * b.y0) (2 * b.x0 * b.y1)) (min (2 * b.x1 * b.y0) (2 * b.x1 * b.y1))

def Box32.v1 (b : Box32) : ℤ :=
  max (max (2 * b.x0 * b.y0) (2 * b.x0 * b.y1)) (max (2 * b.x1 * b.y0) (2 * b.x1 * b.y1))

def Box32.r2Lo (b : Box32) : ℤ := sqLo b.x0 b.x1 + sqLo b.y0 b.y1
def Box32.r2Hi (b : Box32) : ℤ := min ((sqHi b.x0 b.x1 + sqHi b.y0 b.y1) * 961) (578 * 1024)

private lemma sqLo_le {a b : ℤ} {x : ℝ} (ha : (a : ℝ) / 32 ≤ x) (hb : x ≤ (b : ℝ) / 32) :
    (sqLo a b : ℝ) / 1024 ≤ x ^ 2 := by
  unfold sqLo
  split_ifs with h0
  · simp; exact sq_nonneg x
  · have hcases : 0 < a ∨ b < 0 := by omega
    rcases hcases with hpos | hneg
    · have ha_pos : (0 : ℝ) ≤ (a : ℝ) / 32 := by positivity
      have h1 : ((a : ℝ) / 32) ^ 2 ≤ x ^ 2 := by nlinarith
      have hmin : ((min (a * a) (b * b) : ℤ) : ℝ) ≤ (a : ℝ) * (a : ℝ) := by
        have h : ((min (a * a) (b * b) : ℤ) : ℝ) ≤ ((a * a : ℤ) : ℝ) := by
          exact_mod_cast min_le_left (a * a) (b * b)
        rwa [Int.cast_mul] at h
      have h2 : ((min (a * a) (b * b) : ℤ) : ℝ) / 1024 ≤ ((a : ℝ) / 32) ^ 2 := by linarith
      exact h2.trans h1
    · have hb_neg : (b : ℝ) / 32 ≤ 0 := by
        have : (b : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hneg
        linarith
      have h1 : ((b : ℝ) / 32) ^ 2 ≤ x ^ 2 := by nlinarith
      have hmin : ((min (a * a) (b * b) : ℤ) : ℝ) ≤ (b : ℝ) * (b : ℝ) := by
        have h : ((min (a * a) (b * b) : ℤ) : ℝ) ≤ ((b * b : ℤ) : ℝ) := by
          exact_mod_cast min_le_right (a * a) (b * b)
        rwa [Int.cast_mul] at h
      have h2 : ((min (a * a) (b * b) : ℤ) : ℝ) / 1024 ≤ ((b : ℝ) / 32) ^ 2 := by linarith
      exact h2.trans h1

private lemma le_sqHi {a b : ℤ} {x : ℝ} (ha : (a : ℝ) / 32 ≤ x) (hb : x ≤ (b : ℝ) / 32) :
    x ^ 2 ≤ (sqHi a b : ℝ) / 1024 := by
  unfold sqHi
  have h1 : (a : ℝ) * (a : ℝ) ≤ ((max (a * a) (b * b) : ℤ) : ℝ) := by
    have h : ((a * a : ℤ) : ℝ) ≤ ((max (a * a) (b * b) : ℤ) : ℝ) := by
      exact_mod_cast le_max_left (a * a) (b * b)
    rwa [Int.cast_mul] at h
  have h2 : (b : ℝ) * (b : ℝ) ≤ ((max (a * a) (b * b) : ℤ) : ℝ) := by
    have h : ((b * b : ℤ) : ℝ) ≤ ((max (a * a) (b * b) : ℤ) : ℝ) := by
      exact_mod_cast le_max_right (a * a) (b * b)
    rwa [Int.cast_mul] at h
  rcases le_total 0 x with hx | hx
  · have : x ^ 2 ≤ ((b : ℝ) / 32) ^ 2 := by nlinarith
    linarith
  · have : x ^ 2 ≤ ((a : ℝ) / 32) ^ 2 := by nlinarith
    linarith

private lemma prod_in_corners_R {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · have h1 : min (x * c) (x * d) ≤ x * y := by
      rcases le_total 0 x with hx | hx
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hx)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hx)
    have h2 : min (a * c) (b * c) ≤ x * c := by
      rcases le_total 0 c with hc | hc
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hc)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hc)
    have h3 : min (a * d) (b * d) ≤ x * d := by
      rcases le_total 0 d with hd | hd
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hd)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hd)
    exact le_trans (le_min
      (le_min ((min_le_left _ _).trans (min_le_left _ _))
              ((min_le_right _ _).trans (min_le_left _ _)) |>.trans h2)
      (le_min ((min_le_left _ _).trans (min_le_right _ _))
              ((min_le_right _ _).trans (min_le_right _ _)) |>.trans h3)) h1
  · have h1 : x * y ≤ max (x * c) (x * d) := by
      rcases le_total 0 x with hx | hx
      · exact (mul_le_mul_of_nonneg_left hy2 hx).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left hy1 hx).trans (le_max_left _ _)
    have h2 : x * c ≤ max (a * c) (b * c) := by
      rcases le_total 0 c with hc | hc
      · exact (mul_le_mul_of_nonneg_right hx2 hc).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx1 hc).trans (le_max_left _ _)
    have h3 : x * d ≤ max (a * d) (b * d) := by
      rcases le_total 0 d with hd | hd
      · exact (mul_le_mul_of_nonneg_right hx2 hd).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx1 hd).trans (le_max_left _ _)
    exact le_trans h1 (max_le
      (h2.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
                        ((le_max_left _ _).trans (le_max_right _ _))))
      (h3.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
                        ((le_max_right _ _).trans (le_max_right _ _)))))

private lemma Box32.geom_sound {b : Box32} {z : ℂ} (hz : b.mem z)
    (hpar : ‖z‖ ^ 2 ≤ (578 : ℝ) / 961) :
    ((b.u0 : ℝ) / 1024 ≤ (z ^ 2).re ∧ (z ^ 2).re ≤ (b.u1 : ℝ) / 1024) ∧
    ((b.v0 : ℝ) / 1024 ≤ (z ^ 2).im ∧ (z ^ 2).im ≤ (b.v1 : ℝ) / 1024) ∧
    (b.r2Lo : ℝ) / 1024 ≤ ‖z‖ ^ 2 ∧
    ‖z ^ 2‖ ≤ (b.r2Hi : ℝ) / (1024 * 961) := by
  rcases hz with ⟨hx0, hx1, hy0, hy1⟩
  have hx2lo := sqLo_le hx0 hx1
  have hx2hi := le_sqHi hx0 hx1
  have hy2lo := sqLo_le hy0 hy1
  have hy2hi := le_sqHi hy0 hy1
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre_sq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  have him_sq : (z ^ 2).im = 2 * z.re * z.im := by
    rw [sq, Complex.mul_im]; ring
  have hprod := prod_in_corners_R hx0 hx1 hy0 hy1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Box32.u0; push_cast; linarith
  · unfold Box32.u1; push_cast; linarith
  · have m00 : (b.v0 : ℝ) ≤ 2 * (b.x0 : ℝ) * (b.y0 : ℝ) := by
      have : b.v0 ≤ 2 * b.x0 * b.y0 := (min_le_left _ _).trans (min_le_left _ _)
      exact_mod_cast this
    have m01 : (b.v0 : ℝ) ≤ 2 * (b.x0 : ℝ) * (b.y1 : ℝ) := by
      have : b.v0 ≤ 2 * b.x0 * b.y1 := (min_le_left _ _).trans (min_le_right _ _)
      exact_mod_cast this
    have m10 : (b.v0 : ℝ) ≤ 2 * (b.x1 : ℝ) * (b.y0 : ℝ) := by
      have : b.v0 ≤ 2 * b.x1 * b.y0 := (min_le_right _ _).trans (min_le_left _ _)
      exact_mod_cast this
    have m11 : (b.v0 : ℝ) ≤ 2 * (b.x1 : ℝ) * (b.y1 : ℝ) := by
      have : b.v0 ≤ 2 * b.x1 * b.y1 := (min_le_right _ _).trans (min_le_right _ _)
      exact_mod_cast this
    have h1 : (b.v0 : ℝ) / 1024 ≤
        2 * min (min ((b.x0 : ℝ) / 32 * ((b.y0 : ℝ) / 32)) ((b.x0 : ℝ) / 32 * ((b.y1 : ℝ) / 32)))
                (min ((b.x1 : ℝ) / 32 * ((b.y0 : ℝ) / 32)) ((b.x1 : ℝ) / 32 * ((b.y1 : ℝ) / 32))) := by
      simp only [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
    rw [him_sq]; linarith [hprod.1]
  · have m00 : 2 * (b.x0 : ℝ) * (b.y0 : ℝ) ≤ (b.v1 : ℝ) := by
      have : 2 * b.x0 * b.y0 ≤ b.v1 := (le_max_left _ _).trans (le_max_left _ _)
      exact_mod_cast this
    have m01 : 2 * (b.x0 : ℝ) * (b.y1 : ℝ) ≤ (b.v1 : ℝ) := by
      have : 2 * b.x0 * b.y1 ≤ b.v1 := (le_max_right _ _).trans (le_max_left _ _)
      exact_mod_cast this
    have m10 : 2 * (b.x1 : ℝ) * (b.y0 : ℝ) ≤ (b.v1 : ℝ) := by
      have : 2 * b.x1 * b.y0 ≤ b.v1 := (le_max_left _ _).trans (le_max_right _ _)
      exact_mod_cast this
    have m11 : 2 * (b.x1 : ℝ) * (b.y1 : ℝ) ≤ (b.v1 : ℝ) := by
      have : 2 * b.x1 * b.y1 ≤ b.v1 := (le_max_right _ _).trans (le_max_right _ _)
      exact_mod_cast this
    have h1 :
        2 * max (max ((b.x0 : ℝ) / 32 * ((b.y0 : ℝ) / 32)) ((b.x0 : ℝ) / 32 * ((b.y1 : ℝ) / 32)))
                (max ((b.x1 : ℝ) / 32 * ((b.y0 : ℝ) / 32)) ((b.x1 : ℝ) / 32 * ((b.y1 : ℝ) / 32))) ≤
        (b.v1 : ℝ) / 1024 := by
      simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    rw [him_sq]; linarith [hprod.2]
  · unfold Box32.r2Lo; push_cast; linarith
  · rw [norm_pow]
    unfold Box32.r2Hi
    push_cast
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024 * 961)]
    refine le_min ?_ ?_
    · linarith
    · linarith

private lemma re_lin_rect_min {a b c d x y u v : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (u * a - v * c) (u * a - v * d)) (min (u * b - v * c) (u * b - v * d)) ≤
      u * x - v * y := by
  have h1 : min (u * a) (u * b) ≤ u * x := by
    rcases le_total 0 u with hu | hu
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx1 hu)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx2 hu)
  have h2 : min (-v * c) (-v * d) ≤ -v * y := by
    rcases le_total 0 (-v) with hv | hv
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hv)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hv)
  have m1 : min (min (u * a - v * c) (u * a - v * d)) (min (u * b - v * c) (u * b - v * d)) ≤ u * a - v * c :=
    (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min (u * a - v * c) (u * a - v * d)) (min (u * b - v * c) (u * b - v * d)) ≤ u * a - v * d :=
    (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min (u * a - v * c) (u * a - v * d)) (min (u * b - v * c) (u * b - v * d)) ≤ u * b - v * c :=
    (min_le_right _ _).trans (min_le_left _ _)
  have m4 : min (min (u * a - v * c) (u * a - v * d)) (min (u * b - v * c) (u * b - v * d)) ≤ u * b - v * d :=
    (min_le_right _ _).trans (min_le_right _ _)
  rcases min_cases (u * a) (u * b) with ⟨hmin1, _⟩ | ⟨hmin1, _⟩ <;>
    rcases min_cases (-v * c) (-v * d) with ⟨hmin2, _⟩ | ⟨hmin2, _⟩ <;>
    linarith

def linLb (re im : ℤ) (b : Box32) : ℤ :=
  let m := min (min (re * b.x0 - im * b.y0) (re * b.x0 - im * b.y1))
               (min (re * b.x1 - im * b.y0) (re * b.x1 - im * b.y1))
  fdiv (m * SB) 2048

private lemma termCoeffC_re (re im : ℤ) : (termCoeffC 64 re im).re = (re : ℝ) / 64 := by
  unfold termCoeffC
  have h64 : ((64 : ℤ) : ℝ) = 64 := by norm_num
  rw [h64, ← Complex.ofReal_div, ← Complex.ofReal_div]
  simp

private lemma termCoeffC_im (re im : ℤ) : (termCoeffC 64 re im).im = (im : ℝ) / 64 := by
  unfold termCoeffC
  have h64 : ((64 : ℤ) : ℝ) = 64 := by norm_num
  rw [h64, ← Complex.ofReal_div, ← Complex.ofReal_div]
  simp

private lemma linLb_le {re im : ℤ} {b : Box32} {z : ℂ} (hz : b.mem z) :
    (linLb re im b : ℝ) / (SB : ℝ) ≤ (termCoeffC 64 re im * z).re := by
  have hre : (termCoeffC 64 re im * z).re =
      ((re : ℝ) / 64) * z.re - ((im : ℝ) / 64) * z.im := by
    rw [Complex.mul_re, termCoeffC_re, termCoeffC_im]
  rw [hre]
  have hrect := re_lin_rect_min (u := (re : ℝ) / 64) (v := (im : ℝ) / 64)
    hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  set m : ℤ := min (min (re * b.x0 - im * b.y0) (re * b.x0 - im * b.y1))
                   (min (re * b.x1 - im * b.y0) (re * b.x1 - im * b.y1))
  have m00 : (m : ℝ) ≤ (re : ℝ) * (b.x0 : ℝ) - (im : ℝ) * (b.y0 : ℝ) := by
    have : m ≤ re * b.x0 - im * b.y0 := (min_le_left _ _).trans (min_le_left _ _)
    exact_mod_cast this
  have m01 : (m : ℝ) ≤ (re : ℝ) * (b.x0 : ℝ) - (im : ℝ) * (b.y1 : ℝ) := by
    have : m ≤ re * b.x0 - im * b.y1 := (min_le_left _ _).trans (min_le_right _ _)
    exact_mod_cast this
  have m10 : (m : ℝ) ≤ (re : ℝ) * (b.x1 : ℝ) - (im : ℝ) * (b.y0 : ℝ) := by
    have : m ≤ re * b.x1 - im * b.y0 := (min_le_right _ _).trans (min_le_left _ _)
    exact_mod_cast this
  have m11 : (m : ℝ) ≤ (re : ℝ) * (b.x1 : ℝ) - (im : ℝ) * (b.y1 : ℝ) := by
    have : m ≤ re * b.x1 - im * b.y1 := (min_le_right _ _).trans (min_le_right _ _)
    exact_mod_cast this
  have hm_le : (m : ℝ) / 2048 ≤
      min (min ((re : ℝ) / 64 * ((b.x0 : ℝ) / 32) - (im : ℝ) / 64 * ((b.y0 : ℝ) / 32))
               ((re : ℝ) / 64 * ((b.x0 : ℝ) / 32) - (im : ℝ) / 64 * ((b.y1 : ℝ) / 32)))
          (min ((re : ℝ) / 64 * ((b.x1 : ℝ) / 32) - (im : ℝ) / 64 * ((b.y0 : ℝ) / 32))
               ((re : ℝ) / 64 * ((b.x1 : ℝ) / 32) - (im : ℝ) / 64 * ((b.y1 : ℝ) / 32))) :=
    le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  have hfd := fdiv_le_divR (a := m * SB) (b := 2048) (by decide)
  have hdiv := div_le_div_of_nonneg_right hfd (le_of_lt SB_posR)
  have hSB_ne : (SB : ℝ) ≠ 0 := SB_posR.ne'
  have hsimp : ((m * SB : ℤ) : ℝ) / (2048 : ℝ) / (SB : ℝ) = (m : ℝ) / 2048 := by
    push_cast; field_simp
  unfold linLb
  exact hdiv.trans_eq hsimp |>.trans (hm_le.trans hrect)

/-! ### 2. Fan-Triangulation Convex Hull and Bilinear Lower Bounds -/

def inFanTri (a b c p : Pt32) : Bool :=
  let D := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  let c1 := (b.1 - p.1) * (c.2 - p.2) - (b.2 - p.2) * (c.1 - p.1)
  let c2 := (c.1 - p.1) * (a.2 - p.2) - (c.2 - p.2) * (a.1 - p.1)
  let c3 := (a.1 - p.1) * (b.2 - p.2) - (a.2 - p.2) * (b.1 - p.1)
  decide (0 < D ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ c1 + c2 + c3 = D)

def ptInFanList (v0 : Pt32) (p : Pt32) : List Pt32 → Bool
  | a :: b :: rest => inFanTri v0 a b p || ptInFanList v0 p (b :: rest)
  | _ => false

def ptInHull (p : Pt32) : List Pt32 → Bool
  | v0 :: rest => ptInFanList v0 p rest
  | [] => false

def boxInHull (b : Box32) (H : List Pt32) : Bool :=
  ptInHull (b.x0, b.y0) H && ptInHull (b.x0, b.y1) H &&
  ptInHull (b.x1, b.y0) H && ptInHull (b.x1, b.y1) H

private lemma fanTri_linear_min {a b c p : Pt32} (htri : inFanTri a b c p = true)
    (u v : ℝ) :
    min (u * (a.1 : ℝ) - v * (a.2 : ℝ))
      (min (u * (b.1 : ℝ) - v * (b.2 : ℝ)) (u * (c.1 : ℝ) - v * (c.2 : ℝ))) ≤
      u * (p.1 : ℝ) - v * (p.2 : ℝ) := by
  unfold inFanTri at htri
  rw [decide_eq_true_eq] at htri
  rcases htri with ⟨hD, hc1, hc2, hc3, hsum⟩
  set D : ℝ := (((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) : ℤ) : ℝ)
  set c1 : ℝ := (((b.1 - p.1) * (c.2 - p.2) - (b.2 - p.2) * (c.1 - p.1) : ℤ) : ℝ)
  set c2 : ℝ := (((c.1 - p.1) * (a.2 - p.2) - (c.2 - p.2) * (a.1 - p.1) : ℤ) : ℝ)
  set c3 : ℝ := (((a.1 - p.1) * (b.2 - p.2) - (a.2 - p.2) * (b.1 - p.1) : ℤ) : ℝ)
  have hDR : 0 < D := by dsimp [D]; exact_mod_cast hD
  have hc1R : 0 ≤ c1 := by dsimp [c1]; exact_mod_cast hc1
  have hc2R : 0 ≤ c2 := by dsimp [c2]; exact_mod_cast hc2
  have hc3R : 0 ≤ c3 := by dsimp [c3]; exact_mod_cast hc3
  have hsumR : c1 + c2 + c3 = D := by dsimp [D, c1, c2, c3]; exact_mod_cast hsum
  have hx : c1 * (a.1 : ℝ) + c2 * (b.1 : ℝ) + c3 * (c.1 : ℝ) = D * (p.1 : ℝ) := by
    rw [← hsumR]; dsimp [c1, c2, c3]; push_cast; ring
  have hy : c1 * (a.2 : ℝ) + c2 * (b.2 : ℝ) + c3 * (c.2 : ℝ) = D * (p.2 : ℝ) := by
    rw [← hsumR]; dsimp [c1, c2, c3]; push_cast; ring
  set M := min (u * (a.1 : ℝ) - v * (a.2 : ℝ))
      (min (u * (b.1 : ℝ) - v * (b.2 : ℝ)) (u * (c.1 : ℝ) - v * (c.2 : ℝ)))
  have ma : M ≤ u * (a.1 : ℝ) - v * (a.2 : ℝ) := min_le_left _ _
  have mb : M ≤ u * (b.1 : ℝ) - v * (b.2 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have mc : M ≤ u * (c.1 : ℝ) - v * (c.2 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have hcomb : D * (u * (p.1 : ℝ) - v * (p.2 : ℝ)) =
      c1 * (u * (a.1 : ℝ) - v * (a.2 : ℝ)) +
      c2 * (u * (b.1 : ℝ) - v * (b.2 : ℝ)) +
      c3 * (u * (c.1 : ℝ) - v * (c.2 : ℝ)) := by
    calc
      D * (u * (p.1 : ℝ) - v * (p.2 : ℝ)) = u * (D * (p.1 : ℝ)) - v * (D * (p.2 : ℝ)) := by ring
      _ = u * (c1 * (a.1 : ℝ) + c2 * (b.1 : ℝ) + c3 * (c.1 : ℝ)) -
          v * (c1 * (a.2 : ℝ) + c2 * (b.2 : ℝ) + c3 * (c.2 : ℝ)) := by rw [hx, hy]
      _ = _ := by ring
  have h1 : c1 * M ≤ c1 * (u * (a.1 : ℝ) - v * (a.2 : ℝ)) := mul_le_mul_of_nonneg_left ma hc1R
  have h2 : c2 * M ≤ c2 * (u * (b.1 : ℝ) - v * (b.2 : ℝ)) := mul_le_mul_of_nonneg_left mb hc2R
  have h3 : c3 * M ≤ c3 * (u * (c.1 : ℝ) - v * (c.2 : ℝ)) := mul_le_mul_of_nonneg_left mc hc3R
  have hDM : D * M ≤ D * (u * (p.1 : ℝ) - v * (p.2 : ℝ)) := by
    rw [hcomb, ← hsumR]; linarith
  exact le_of_mul_le_mul_left hDM hDR

private lemma ptInFanList_linear_min {v0 p : Pt32} {rest : List Pt32}
    (h : ptInFanList v0 p rest = true) (u v M : ℝ)
    (hv0 : M ≤ u * (v0.1 : ℝ) - v * (v0.2 : ℝ))
    (hrest : ∀ q ∈ rest, M ≤ u * (q.1 : ℝ) - v * (q.2 : ℝ)) :
    M ≤ u * (p.1 : ℝ) - v * (p.2 : ℝ) := by
  induction rest with
  | nil => simp [ptInFanList] at h
  | cons a tl ih =>
    cases tl with
    | nil => simp [ptInFanList] at h
    | cons b tl' =>
      simp only [ptInFanList, Bool.or_eq_true] at h
      rcases h with htri | hrec
      · have hm := fanTri_linear_min htri u v
        have ha := hrest a (List.mem_cons_self)
        have hb := hrest b (List.mem_cons_of_mem _ List.mem_cons_self)
        exact le_trans (le_min hv0 (le_min ha hb)) hm
      · exact ih hrec (fun q hq => hrest q (List.mem_cons_of_mem _ hq))

private lemma boxInHull_linear_min {b : Box32} {H : List Pt32} (hH : boxInHull b H = true)
    {w : ℂ} (hw : b.mem w) (u v M : ℝ)
    (hM : ∀ q ∈ H, M ≤ u * ((q.1 : ℝ) / 32) - v * ((q.2 : ℝ) / 32)) :
    M ≤ u * w.re - v * w.im := by
  cases H with
  | nil => simp [boxInHull, ptInHull] at hH
  | cons v0 rest =>
    simp only [boxInHull, ptInHull, Bool.and_eq_true] at hH
    rcases hH with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
    have hM32 : ∀ q ∈ v0 :: rest, 32 * M ≤ u * (q.1 : ℝ) - v * (q.2 : ℝ) := by
      intro q hq
      have := hM q hq
      linarith
    have hv0 := hM32 v0 List.mem_cons_self
    have hrest : ∀ q ∈ rest, 32 * M ≤ u * (q.1 : ℝ) - v * (q.2 : ℝ) :=
      fun q hq => hM32 q (List.mem_cons_of_mem _ hq)
    have c00 := ptInFanList_linear_min h00 u v (32 * M) hv0 hrest
    have c01 := ptInFanList_linear_min h01 u v (32 * M) hv0 hrest
    have c10 := ptInFanList_linear_min h10 u v (32 * M) hv0 hrest
    have c11 := ptInFanList_linear_min h11 u v (32 * M) hv0 hrest
    have hrect := re_lin_rect_min (u := u) (v := v) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    have hmin : M ≤ min (min (u * ((b.x0 : ℝ) / 32) - v * ((b.y0 : ℝ) / 32))
                             (u * ((b.x0 : ℝ) / 32) - v * ((b.y1 : ℝ) / 32)))
                        (min (u * ((b.x1 : ℝ) / 32) - v * ((b.y0 : ℝ) / 32))
                             (u * ((b.x1 : ℝ) / 32) - v * ((b.y1 : ℝ) / 32))) := by
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith
    exact hmin.trans hrect

def minCornerHull (cr ci : ℤ) : List Pt32 → ℤ
  | [] => 0
  | [q] => cr * q.1 - ci * q.2
  | q :: rest => min (cr * q.1 - ci * q.2) (minCornerHull cr ci rest)

private lemma minCornerHull_le (cr ci : ℤ) :
    ∀ {H : List Pt32}, ∀ q ∈ H, minCornerHull cr ci H ≤ cr * q.1 - ci * q.2
  | [], _, hq => by cases hq
  | [a], q, hq => by
    simp only [List.mem_singleton] at hq; subst hq; exact le_rfl
  | a :: b :: rest, q, hq => by
    simp only [minCornerHull]
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (minCornerHull_le cr ci q (List.mem_cons.mpr hmem))

def minSqHull (re im : ℤ) (b : Box32) (H : List Pt32) : ℤ :=
  let u0 := b.u0; let u1 := b.u1; let v0 := b.v0; let v1 := b.v1
  let m00 := minCornerHull (re * u0 - im * v0) (re * v0 + im * u0) H
  let m01 := minCornerHull (re * u0 - im * v1) (re * v1 + im * u0) H
  let m10 := minCornerHull (re * u1 - im * v0) (re * v0 + im * u1) H
  let m11 := minCornerHull (re * u1 - im * v1) (re * v1 + im * u1) H
  min (min m00 m01) (min m10 m11)

def quadLb (re im absHi : ℤ) (b : Box32) (H : List Pt32) (mNum : ℤ) : ℤ :=
  if re == 0 && im == 0 then 0
  else
    let disc := -cdiv (absHi * b.r2Hi * mNum * 1000) (64 * 1024 * 961 * 200)
    let hl := fdiv (minSqHull re im b H * SB) 2097152
    min disc hl

def linDiscLb (absHi mNum : ℤ) : ℤ :=
  -cdiv (absHi * mNum * 1000) (64 * 200)

private lemma termCoeffC_norm_le {re im absHi : ℤ} (hnn : 0 ≤ absHi)
    (hsq : (re * re + im * im) * 1000000000000 ≤ absHi * absHi) :
    ‖termCoeffC 64 re im‖ ≤ (absHi : ℝ) / (64 * 1000000) := by
  have hns : ‖termCoeffC 64 re im‖ ^ 2 = ((re : ℝ) ^ 2 + (im : ℝ) ^ 2) / 4096 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, termCoeffC_re, termCoeffC_im]; ring
  have hsqR : ((re : ℝ) * (re : ℝ) + (im : ℝ) * (im : ℝ)) * 1000000000000 ≤
      (absHi : ℝ) * (absHi : ℝ) := by exact_mod_cast hsq
  have hle : ‖termCoeffC 64 re im‖ ^ 2 ≤ ((absHi : ℝ) / (64 * 1000000)) ^ 2 := by
    rw [hns]; linarith
  have hnn1 : 0 ≤ ‖termCoeffC 64 re im‖ := norm_nonneg _
  have hnn2 : 0 ≤ (absHi : ℝ) / (64 * 1000000) := by
    have : (0 : ℝ) ≤ (absHi : ℝ) := by exact_mod_cast hnn
    positivity
  nlinarith

private lemma linDiscLb_le {re im absHi mNum : ℤ} {w : ℂ}
    (hnn : 0 ≤ absHi)
    (hsq : (re * re + im * im) * 1000000000000 ≤ absHi * absHi)
    (hw : ‖w‖ ≤ (mNum : ℝ) / 200) :
    (linDiscLb absHi mNum : ℝ) / (SB : ℝ) ≤ (termCoeffC 64 re im * w).re := by
  have hre_ge : -‖termCoeffC 64 re im * w‖ ≤ (termCoeffC 64 re im * w).re := by
    have := Complex.abs_re_le_norm (termCoeffC 64 re im * w)
    exact (abs_le.mp this).1
  have hnorm : ‖termCoeffC 64 re im * w‖ ≤ ((absHi : ℝ) / (64 * 1000000)) * ((mNum : ℝ) / 200) := by
    rw [norm_mul]
    exact mul_le_mul (termCoeffC_norm_le hnn hsq) hw (norm_nonneg w) (by
      have : (0 : ℝ) ≤ (absHi : ℝ) := by exact_mod_cast hnn
      positivity)
  have hcd := divR_le_cdiv (a := absHi * mNum * 1000) (b := 64 * 200) (by decide)
  have hdiv := div_le_div_of_nonneg_right hcd (le_of_lt SB_posR)
  have heq : ((absHi : ℝ) / (64 * 1000000)) * ((mNum : ℝ) / 200) =
      ((absHi * mNum * 1000 : ℤ) : ℝ) / ((64 * 200 : ℤ) : ℝ) / (SB : ℝ) := by
    unfold SB; push_cast; ring
  unfold linDiscLb
  rw [Int.cast_neg, neg_div]
  linarith

private lemma quadLb_le {re im absHi mNum : ℤ} {b : Box32} {H : List Pt32} {z w : ℂ}
    (hnn : 0 ≤ absHi)
    (hsq : (re * re + im * im) * 1000000000000 ≤ absHi * absHi)
    (hz : b.mem z) (hpar : ‖z‖ ^ 2 ≤ (578 : ℝ) / 961)
    (hw : ‖w‖ ≤ (mNum : ℝ) / 200 ∨ ∃ bw : Box32, boxInHull bw H = true ∧ bw.mem w) :
    (quadLb re im absHi b H mNum : ℝ) / (SB : ℝ) ≤ (termCoeffC 64 re im * (z ^ 2 * w)).re := by
  unfold quadLb
  split_ifs with h0
  · simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨rfl, rfl⟩
    have hc0 : termCoeffC 64 0 0 = 0 := by unfold termCoeffC; simp
    rw [hc0, zero_mul, Complex.zero_re]; norm_num
  · dsimp only
    have hgeom := b.geom_sound hz hpar
    rcases hw with hw_disc | ⟨bw, hbw_hull, hbw_mem⟩
    · have hmin_le : ((min (-cdiv (absHi * b.r2Hi * mNum * 1000) (64 * 1024 * 961 * 200))
          (fdiv (minSqHull re im b H * SB) 2097152) : ℤ) : ℝ) / (SB : ℝ) ≤
          ((-cdiv (absHi * b.r2Hi * mNum * 1000) (64 * 1024 * 961 * 200) : ℤ) : ℝ) / (SB : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt SB_posR)
        exact_mod_cast min_le_left _ _
      refine hmin_le.trans ?_
      have hre_ge : -‖termCoeffC 64 re im * (z ^ 2 * w)‖ ≤
          (termCoeffC 64 re im * (z ^ 2 * w)).re := (abs_le.mp (Complex.abs_re_le_norm _)).1
      have hr2_nn : (0 : ℝ) ≤ (b.r2Hi : ℝ) / (1024 * 961) :=
        (norm_nonneg (z ^ 2)).trans hgeom.2.2.2
      have habs_nn : (0 : ℝ) ≤ (absHi : ℝ) / (64 * 1000000) := by
        have : (0 : ℝ) ≤ (absHi : ℝ) := by exact_mod_cast hnn
        positivity
      have hnorm : ‖termCoeffC 64 re im * (z ^ 2 * w)‖ ≤
          ((absHi : ℝ) / (64 * 1000000)) * ((b.r2Hi : ℝ) / (1024 * 961)) * ((mNum : ℝ) / 200) := by
        rw [norm_mul, norm_mul, ← mul_assoc]
        have h1 := mul_le_mul (termCoeffC_norm_le hnn hsq) hgeom.2.2.2 (norm_nonneg _) habs_nn
        exact mul_le_mul h1 hw_disc (norm_nonneg w) (mul_nonneg habs_nn hr2_nn)
      have hcd := divR_le_cdiv (a := absHi * b.r2Hi * mNum * 1000) (b := 64 * 1024 * 961 * 200)
        (by decide)
      have hdiv := div_le_div_of_nonneg_right hcd (le_of_lt SB_posR)
      have heq : ((absHi : ℝ) / (64 * 1000000)) * ((b.r2Hi : ℝ) / (1024 * 961)) * ((mNum : ℝ) / 200) =
          ((absHi * b.r2Hi * mNum * 1000 : ℤ) : ℝ) / ((64 * 1024 * 961 * 200 : ℤ) : ℝ) / (SB : ℝ) := by
        unfold SB; push_cast; ring
      rw [Int.cast_neg, neg_div]
      linarith
    · have hmin_le : ((min (-cdiv (absHi * b.r2Hi * mNum * 1000) (64 * 1024 * 961 * 200))
          (fdiv (minSqHull re im b H * SB) 2097152) : ℤ) : ℝ) / (SB : ℝ) ≤
          ((fdiv (minSqHull re im b H * SB) 2097152 : ℤ) : ℝ) / (SB : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt SB_posR)
        exact_mod_cast min_le_right _ _
      refine hmin_le.trans ?_
      have hfd := fdiv_le_divR (a := minSqHull re im b H * SB) (b := 2097152) (by decide)
      have hdiv := div_le_div_of_nonneg_right hfd (le_of_lt SB_posR)
      have hSB_ne : (SB : ℝ) ≠ 0 := SB_posR.ne'
      have hsimp : ((minSqHull re im b H * SB : ℤ) : ℝ) / (2097152 : ℝ) / (SB : ℝ) =
          (minSqHull re im b H : ℝ) / 2097152 := by push_cast; field_simp
      refine hdiv.trans_eq hsimp |>.trans ?_
      have hre_cw : (termCoeffC 64 re im * (z ^ 2 * w)).re =
          ((termCoeffC 64 re im * w).re) * (z ^ 2).re -
          ((termCoeffC 64 re im * w).im) * (z ^ 2).im := by
        have : termCoeffC 64 re im * (z ^ 2 * w) = (termCoeffC 64 re im * w) * z ^ 2 := by ring
        rw [this, Complex.mul_re]
      rw [hre_cw]
      have hrect := re_lin_rect_min
        (u := (termCoeffC 64 re im * w).re) (v := (termCoeffC 64 re im * w).im)
        hgeom.1.1 hgeom.1.2 hgeom.2.1.1 hgeom.2.1.2
      have hcorner : ∀ (uu vv : ℤ),
          (minCornerHull (re * uu - im * vv) (re * vv + im * uu) H : ℝ) / 2097152 ≤
            (termCoeffC 64 re im * w).re * ((uu : ℝ) / 1024) -
            (termCoeffC 64 re im * w).im * ((vv : ℝ) / 1024) := by
        intro uu vv
        have hlin_w : (termCoeffC 64 re im * w).re * ((uu : ℝ) / 1024) -
            (termCoeffC 64 re im * w).im * ((vv : ℝ) / 1024) =
            (((re * uu - im * vv : ℤ) : ℝ) / 65536) * w.re -
            (((re * vv + im * uu : ℤ) : ℝ) / 65536) * w.im := by
          rw [Complex.mul_re, Complex.mul_im, termCoeffC_re, termCoeffC_im]; push_cast; ring
        rw [hlin_w]
        refine boxInHull_linear_min hbw_hull hbw_mem _ _ _ fun q hq => ?_
        have hle := minCornerHull_le (re * uu - im * vv) (re * vv + im * uu) q hq
        have hleR : (minCornerHull (re * uu - im * vv) (re * vv + im * uu) H : ℝ) ≤
            (((re * uu - im * vv) * q.1 - (re * vv + im * uu) * q.2 : ℤ) : ℝ) := by
          exact_mod_cast hle
        push_cast at hleR ⊢
        linarith
      have hc00 := hcorner b.u0 b.v0
      have hc01 := hcorner b.u0 b.v1
      have hc10 := hcorner b.u1 b.v0
      have hc11 := hcorner b.u1 b.v1
      have m00 : (minSqHull re im b H : ℝ) ≤
          (minCornerHull (re * b.u0 - im * b.v0) (re * b.v0 + im * b.u0) H : ℝ) := by
        exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
      have m01 : (minSqHull re im b H : ℝ) ≤
          (minCornerHull (re * b.u0 - im * b.v1) (re * b.v1 + im * b.u0) H : ℝ) := by
        exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
      have m10 : (minSqHull re im b H : ℝ) ≤
          (minCornerHull (re * b.u1 - im * b.v0) (re * b.v0 + im * b.u1) H : ℝ) := by
        exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
      have m11 : (minSqHull re im b H : ℝ) ≤
          (minCornerHull (re * b.u1 - im * b.v1) (re * b.v1 + im * b.u1) H : ℝ) := by
        exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
      have hmin_cast : (minSqHull re im b H : ℝ) / 2097152 ≤
          min (min ((termCoeffC 64 re im * w).re * ((b.u0 : ℝ) / 1024) -
                    (termCoeffC 64 re im * w).im * ((b.v0 : ℝ) / 1024))
                   ((termCoeffC 64 re im * w).re * ((b.u0 : ℝ) / 1024) -
                    (termCoeffC 64 re im * w).im * ((b.v1 : ℝ) / 1024)))
              (min ((termCoeffC 64 re im * w).re * ((b.u1 : ℝ) / 1024) -
                    (termCoeffC 64 re im * w).im * ((b.v0 : ℝ) / 1024))
                   ((termCoeffC 64 re im * w).re * ((b.u1 : ℝ) / 1024) -
                    (termCoeffC 64 re im * w).im * ((b.v1 : ℝ) / 1024))) :=
        le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
      exact hmin_cast.trans hrect

/-! ### 3. Certified `P5R`, `P5L`, `P6` Duality Inequalities & Edge/Endpoint Soundness -/

def P5R_a0_hi : Fin 7 → ℤ
  | 0 => 19000000
  | 1 => 22000000
  | 2 => 0
  | 3 => 22671569
  | 4 => 22671569
  | 5 => 23345236
  | 6 => 23345236

def P5R_a4_hi : Fin 7 → ℤ
  | 0 => 16000000
  | 1 => 11000000
  | 2 => 21000000
  | 3 => 10770330
  | 4 => 10770330
  | 5 => 11180340
  | 6 => 11180340

def P6_a0_hi : Fin 11 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 34000000
  | 6 => 32249031
  | 7 => 32249031
  | 8 => 13601471
  | 9 => 13601471
  | 10 => 18867963

def P6_a5_hi : Fin 11 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1000000
  | 5 => 30000000
  | 6 => 32249031
  | 7 => 32249031
  | 8 => 2236068
  | 9 => 2236068
  | 10 => 18357560

private theorem check_absHi_P5 :
    ∀ m : Fin 7, 0 ≤ P5R_a0_hi m ∧ 0 ≤ P5R_a4_hi m ∧
      ((P5R_coeffs m 0).1 * (P5R_coeffs m 0).1 + (P5R_coeffs m 0).2 * (P5R_coeffs m 0).2) *
        1000000000000 ≤ P5R_a0_hi m * P5R_a0_hi m ∧
      ((P5R_coeffs m 4).1 * (P5R_coeffs m 4).1 + (P5R_coeffs m 4).2 * (P5R_coeffs m 4).2) *
        1000000000000 ≤ P5R_a4_hi m * P5R_a4_hi m := by decide

private theorem check_absHi_P6 :
    ∀ m : Fin 11, 0 ≤ P6_a0_hi m ∧ 0 ≤ P6_a5_hi m ∧
      ((P6_coeffs m 0).1 * (P6_coeffs m 0).1 + (P6_coeffs m 0).2 * (P6_coeffs m 0).2) *
        1000000000000 ≤ P6_a0_hi m * P6_a0_hi m ∧
      ((P6_coeffs m 5).1 * (P6_coeffs m 5).1 + (P6_coeffs m 5).2 * (P6_coeffs m 5).2) *
        1000000000000 ≤ P6_a5_hi m * P6_a5_hi m := by decide

def rhs5 (m : Fin 7) : ℤ := cdiv (50 * P5R_U1e6 m * 1000) 31
def rhs6 (m : Fin 11) : ℤ := cdiv (50 * P6_U1e6 m * 1000) 31

def checkP5R (m : Fin 7) (b : Box32) (H : List Pt32) : Bool :=
  let c1 := P5R_coeffs m 1
  let c2 := P5R_coeffs m 2
  let c3 := P5R_coeffs m 3
  let c4 := P5R_coeffs m 4
  let lhs := fdiv ((c1.1 + c2.1) * SB) 64 + linLb c3.1 c3.2 b +
             linDiscLb (P5R_a0_hi m) 43 + quadLb c4.1 c4.2 (P5R_a4_hi m) b H 29
  decide (rhs5 m < lhs)

def checkP5L (m : Fin 7) (b : Box32) (H : List Pt32) : Bool :=
  let c0 := P5R_coeffs m 4
  let c1 := P5R_coeffs m 3
  let c2 := P5R_coeffs m 2
  let c3 := P5R_coeffs m 1
  let lhs := fdiv ((c2.1 + c3.1) * SB) 64 + linLb c1.1 c1.2 b +
             quadLb c0.1 c0.2 (P5R_a4_hi m) b H 43 + linDiscLb (P5R_a0_hi m) 29
  decide (rhs5 m < lhs)

def computeLv (m : Fin 11) (b : Box32) (H : List Pt32) : ℤ :=
  let c0 := P6_coeffs m 0
  let c1 := P6_coeffs m 1
  linLb c1.1 c1.2 b + quadLb c0.1 c0.2 (P6_a0_hi m) b H 43

def computeRv (m : Fin 11) (b : Box32) (H : List Pt32) : ℤ :=
  let c2 := P6_coeffs m 2
  let c3 := P6_coeffs m 3
  let c4 := P6_coeffs m 4
  let c5 := P6_coeffs m 5
  fdiv ((c2.1 + c3.1) * SB) 64 + linLb c4.1 c4.2 b + quadLb c5.1 c5.2 (P6_a5_hi m) b H 29

def computeLR (b : Box32) (H : List Pt32) : Arr11 ℤ × Arr11 ℤ :=
  (Arr11.mkBy (fun m => computeLv m b H), Arr11.mkBy (fun m => computeRv m b H))

def edgeKilledFast (bu bv : Box32) (lvu rvv : Arr11 ℤ) : Bool :=
  decide ((bu.r2Lo + bv.r2Lo) * 961 > 578 * 1024) ||
  decide (rhs6 0 < lvu.v0 + rvv.v0) ||
  decide (rhs6 1 < lvu.v1 + rvv.v1) ||
  decide (rhs6 2 < lvu.v2 + rvv.v2) ||
  decide (rhs6 3 < lvu.v3 + rvv.v3) ||
  decide (rhs6 4 < lvu.v4 + rvv.v4) ||
  decide (rhs6 5 < lvu.v5 + rvv.v5) ||
  decide (rhs6 6 < lvu.v6 + rvv.v6) ||
  decide (rhs6 7 < lvu.v7 + rvv.v7) ||
  decide (rhs6 8 < lvu.v8 + rvv.v8) ||
  decide (rhs6 9 < lvu.v9 + rvv.v9) ||
  decide (rhs6 10 < lvu.v10 + rvv.v10)

private lemma termCoeffC_re_one (a b : ℤ) :
    (termCoeffC 64 a b * 1).re = (a : ℝ) / 64 := by
  rw [mul_one, termCoeffC_re]

private lemma const_fdiv_le (a b : ℤ) :
    (fdiv ((a + b) * SB) 64 : ℝ) / (SB : ℝ) ≤ (a : ℝ) / 64 + (b : ℝ) / 64 := by
  have hfd := fdiv_le_divR (a := (a + b) * SB) (b := 64) (by decide)
  have hdiv := div_le_div_of_nonneg_right hfd (le_of_lt SB_posR)
  have hSB_ne : (SB : ℝ) ≠ 0 := SB_posR.ne'
  refine hdiv.trans_eq ?_
  push_cast; field_simp

private lemma rhs_gamma_le (U : ℤ) :
    Erdos513.gamma0 * ((U : ℝ) / 1000000) ≤ (cdiv (50 * U * 1000) 31 : ℝ) / (SB : ℝ) := by
  have hcd := divR_le_cdiv (a := 50 * U * 1000) (b := 31) (by decide)
  have hdiv := div_le_div_of_nonneg_right hcd (le_of_lt SB_posR)
  refine le_trans ?_ hdiv
  unfold Erdos513.gamma0 SB; push_cast; ring_nf; exact le_rfl

private lemma dual_P5R_ineq {c : ℤ → ℂ} (hc : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hc1 : c 1 = 1) (m : Fin 7) :
    (termCoeffC 64 (P5R_coeffs m 0).1 (P5R_coeffs m 0).2 * c (-1)).re +
    ((P5R_coeffs m 1).1 : ℝ) / 64 + ((P5R_coeffs m 2).1 : ℝ) / 64 +
    (termCoeffC 64 (P5R_coeffs m 3).1 (P5R_coeffs m 3).2 * c 2).re +
    (termCoeffC 64 (P5R_coeffs m 4).1 (P5R_coeffs m 4).2 * c 3).re ≤
      (rhs5 m : ℝ) / (SB : ℝ) := by
  have hnodup : ((P5R_terms m).map Prod.fst).Nodup := by
    simp only [P5R_terms, fwdP5Terms, List.map_cons, List.map_nil]; decide
  have hd := dual_bound_polyTrigEval hc 64 (P5R_terms m) hnodup
  have hL1 := L1_P5R_le m
  have hγ_nn : (0 : ℝ) ≤ Erdos513.gamma0 := by unfold Erdos513.gamma0; norm_num
  have hbd := hd.trans (mul_le_mul_of_nonneg_left hL1 hγ_nn) |>.trans (rhs_gamma_le (P5R_U1e6 m))
  unfold P5R_terms fwdP5Terms at hbd
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Complex.add_re, hc0, hc1, termCoeffC_re_one] at hbd
  unfold rhs5
  linarith

private lemma dual_P5L_ineq {c : ℤ → ℂ} (hc : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hc1 : c 1 = 1) (m : Fin 7) :
    (termCoeffC 64 (P5R_coeffs m 4).1 (P5R_coeffs m 4).2 * c (-2)).re +
    (termCoeffC 64 (P5R_coeffs m 3).1 (P5R_coeffs m 3).2 * c (-1)).re +
    ((P5R_coeffs m 2).1 : ℝ) / 64 + ((P5R_coeffs m 1).1 : ℝ) / 64 +
    (termCoeffC 64 (P5R_coeffs m 0).1 (P5R_coeffs m 0).2 * c 2).re ≤
      (rhs5 m : ℝ) / (SB : ℝ) := by
  have hnodup : ((P5L_terms m).map Prod.fst).Nodup := by
    simp only [P5L_terms, revP5Terms, List.map_cons, List.map_nil]; decide
  have hd := dual_bound_polyTrigEval hc 64 (P5L_terms m) hnodup
  have hL1 := L1_P5L_le m
  have hγ_nn : (0 : ℝ) ≤ Erdos513.gamma0 := by unfold Erdos513.gamma0; norm_num
  have hbd := hd.trans (mul_le_mul_of_nonneg_left hL1 hγ_nn) |>.trans (rhs_gamma_le (P5R_U1e6 m))
  unfold P5L_terms revP5Terms at hbd
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Complex.add_re, hc0, hc1, termCoeffC_re_one] at hbd
  unfold rhs5
  linarith

private lemma dual_P6_ineq {c : ℤ → ℂ} (hc : JumpRadii.HasDualBound Erdos513.gamma0 c)
    (hc0 : c 0 = 1) (hc1 : c 1 = 1) (m : Fin 11) :
    (termCoeffC 64 (P6_coeffs m 0).1 (P6_coeffs m 0).2 * c (-2)).re +
    (termCoeffC 64 (P6_coeffs m 1).1 (P6_coeffs m 1).2 * c (-1)).re +
    ((P6_coeffs m 2).1 : ℝ) / 64 + ((P6_coeffs m 3).1 : ℝ) / 64 +
    (termCoeffC 64 (P6_coeffs m 4).1 (P6_coeffs m 4).2 * c 2).re +
    (termCoeffC 64 (P6_coeffs m 5).1 (P6_coeffs m 5).2 * c 3).re ≤
      (rhs6 m : ℝ) / (SB : ℝ) := by
  have hnodup : ((P6_terms m).map Prod.fst).Nodup := by
    simp only [P6_terms, List.map_cons, List.map_nil]; decide
  have hd := dual_bound_polyTrigEval hc 64 (P6_terms m) hnodup
  have hL1 := L1_P6_le m
  have hγ_nn : (0 : ℝ) ≤ Erdos513.gamma0 := by unfold Erdos513.gamma0; norm_num
  have hbd := hd.trans (mul_le_mul_of_nonneg_left hL1 hγ_nn) |>.trans (rhs_gamma_le (P6_U1e6 m))
  unfold P6_terms at hbd
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Complex.add_re, hc0, hc1, termCoeffC_re_one] at hbd
  unfold rhs6
  linarith

private lemma checkP5R_contradiction {c : ℤ → ℂ} {b : Box32} {H : List Pt32} {wR : ℂ} {m : Fin 7}
    (hc : JumpRadii.HasDualBound Erdos513.gamma0 c) (hc0 : c 0 = 1) (hc1 : c 1 = 1)
    (hleft : ‖c (-1)‖ ≤ Erdos513.Mneq)
    (hz : b.mem (c 2)) (hpar : ‖c 2‖ ^ 2 ≤ (578 : ℝ) / 961)
    (hc3 : c 3 = (c 2) ^ 2 * wR)
    (hwR : ‖wR‖ ≤ Erdos513.Mgt ∨ ∃ bw : Box32, boxInHull bw H = true ∧ bw.mem wR)
    (hchk : checkP5R m b H = true) : False := by
  unfold checkP5R at hchk
  rw [decide_eq_true_eq] at hchk
  have habs := check_absHi_P5 m
  have hd := dual_P5R_ineq hc hc0 hc1 m
  have h0 := linDiscLb_le habs.1 habs.2.2.1 (mNum := 43)
    (by unfold Erdos513.Mneq at hleft; push_cast; exact hleft)
  have h12 := const_fdiv_le (P5R_coeffs m 1).1 (P5R_coeffs m 2).1
  have h3 := linLb_le (re := (P5R_coeffs m 3).1) (im := (P5R_coeffs m 3).2) hz
  have h4 := quadLb_le habs.2.1 habs.2.2.2 hz hpar (mNum := 29)
    (by simpa [Erdos513.Mgt] using hwR)
  rw [← hc3] at h4
  have hlt : (rhs5 m : ℝ) / (SB : ℝ) <
      ((fdiv (((P5R_coeffs m 1).1 + (P5R_coeffs m 2).1) * SB) 64 +
        linLb (P5R_coeffs m 3).1 (P5R_coeffs m 3).2 b +
        linDiscLb (P5R_a0_hi m) 43 +
        quadLb (P5R_coeffs m 4).1 (P5R_coeffs m 4).2 (P5R_a4_hi m) b H 29 : ℤ) : ℝ) / (SB : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hchk) SB_posR
  push_cast at hlt
  simp only [add_div] at hlt
  linarith

private lemma checkP5L_contradiction {c : ℤ → ℂ} {b : Box32} {H : List Pt32} {wL : ℂ} {m : Fin 7}
    (hc : JumpRadii.HasDualBound Erdos513.gamma0 c) (hc0 : c 0 = 1) (hc1 : c 1 = 1)
    (hright : ‖c 2‖ ≤ Erdos513.Mgt)
    (hz : b.mem (c (-1))) (hpar : ‖c (-1)‖ ^ 2 ≤ (578 : ℝ) / 961)
    (hcm2 : c (-2) = (c (-1)) ^ 2 * wL)
    (hwL : ‖wL‖ ≤ Erdos513.Mneq ∨ ∃ bw : Box32, boxInHull bw H = true ∧ bw.mem wL)
    (hchk : checkP5L m b H = true) : False := by
  unfold checkP5L at hchk
  rw [decide_eq_true_eq] at hchk
  have habs := check_absHi_P5 m
  have hd := dual_P5L_ineq hc hc0 hc1 m
  have h0 := quadLb_le habs.2.1 habs.2.2.2 hz hpar (mNum := 43)
    (by simpa [Erdos513.Mneq] using hwL)
  rw [← hcm2] at h0
  have h1 := linLb_le (re := (P5R_coeffs m 3).1) (im := (P5R_coeffs m 3).2) hz
  have h23 := const_fdiv_le (P5R_coeffs m 2).1 (P5R_coeffs m 1).1
  have h4 := linDiscLb_le habs.1 habs.2.2.1 (mNum := 29)
    (by unfold Erdos513.Mgt at hright; push_cast; exact hright)
  have hlt : (rhs5 m : ℝ) / (SB : ℝ) <
      ((fdiv (((P5R_coeffs m 2).1 + (P5R_coeffs m 1).1) * SB) 64 +
        linLb (P5R_coeffs m 3).1 (P5R_coeffs m 3).2 b +
        quadLb (P5R_coeffs m 4).1 (P5R_coeffs m 4).2 (P5R_a4_hi m) b H 43 +
        linDiscLb (P5R_a0_hi m) 29 : ℤ) : ℝ) / (SB : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hchk) SB_posR
  push_cast at hlt
  simp only [add_div] at hlt
  linarith

private lemma edgeKilled_contradiction {c : ℤ → ℂ} {bu bv : Box32} {H : List Pt32} {wL wR : ℂ}
    (hc : JumpRadii.HasDualBound Erdos513.gamma0 c) (hc0 : c 0 = 1) (hc1 : c 1 = 1)
    (hpar : ‖c (-1)‖ ^ 2 + ‖c 2‖ ^ 2 ≤ (578 : ℝ) / 961)
    (hu : bu.mem (c (-1))) (hv : bv.mem (c 2))
    (hcm2 : c (-2) = (c (-1)) ^ 2 * wL) (hc3 : c 3 = (c 2) ^ 2 * wR)
    (hwL : ‖wL‖ ≤ Erdos513.Mneq ∨ ∃ bw : Box32, boxInHull bw H = true ∧ bw.mem wL)
    (hwR : ‖wR‖ ≤ Erdos513.Mgt ∨ ∃ bw : Box32, boxInHull bw H = true ∧ bw.mem wR)
    (hchk : edgeKilledFast bu bv (computeLR bu H).1 (computeLR bv H).2 = true) : False := by
  have hparU : ‖c (-1)‖ ^ 2 ≤ (578 : ℝ) / 961 := by nlinarith [sq_nonneg ‖c 2‖]
  have hparV : ‖c 2‖ ^ 2 ≤ (578 : ℝ) / 961 := by nlinarith [sq_nonneg ‖c (-1)‖]
  have hP6_kill : ∀ m : Fin 11, rhs6 m < computeLv m bu H + computeRv m bv H → False := by
    intro m hlt_int
    have habs := check_absHi_P6 m
    have hd := dual_P6_ineq hc hc0 hc1 m
    have h0 := quadLb_le habs.1 habs.2.2.1 hu hparU (mNum := 43)
      (by simpa [Erdos513.Mneq] using hwL)
    rw [← hcm2] at h0
    have h1 := linLb_le (re := (P6_coeffs m 1).1) (im := (P6_coeffs m 1).2) hu
    have h23 := const_fdiv_le (P6_coeffs m 2).1 (P6_coeffs m 3).1
    have h4 := linLb_le (re := (P6_coeffs m 4).1) (im := (P6_coeffs m 4).2) hv
    have h5 := quadLb_le habs.2.1 habs.2.2.2 hv hparV (mNum := 29)
      (by simpa [Erdos513.Mgt] using hwR)
    rw [← hc3] at h5
    have hlt : (rhs6 m : ℝ) / (SB : ℝ) <
        ((computeLv m bu H + computeRv m bv H : ℤ) : ℝ) / (SB : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt_int) SB_posR
    unfold computeLv computeRv at hlt
    push_cast at hlt
    simp only [add_div] at hlt
    linarith
  unfold edgeKilledFast computeLR Arr11.mkBy at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ((((((((((hparse | h0) | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
  · have hgu := (bu.geom_sound hu hparU).2.2.1
    have hgv := (bv.geom_sound hv hparV).2.2.1
    have hgt : ((578 * 1024 : ℤ) : ℝ) < (((bu.r2Lo + bv.r2Lo) * 961 : ℤ) : ℝ) := by
      exact_mod_cast hparse
    push_cast at hgt
    linarith
  · exact hP6_kill 0 h0
  · exact hP6_kill 1 h1
  · exact hP6_kill 2 h2
  · exact hP6_kill 3 h3
  · exact hP6_kill 4 h4
  · exact hP6_kill 5 h5
  · exact hP6_kill 6 h6
  · exact hP6_kill 7 h7
  · exact hP6_kill 8 h8
  · exact hP6_kill 9 h9
  · exact hP6_kill 10 h10

/-! ### 4. Quadtree Continuous Disc Cover Soundness -/

inductive QTree where
  | out
  | box (idx : ℕ)
  | split (q00 q01 q10 q11 : QTree)
  deriving DecidableEq

def checkQTree (boxAt : ℕ → Box32) (killRound : ℕ → ℕ) (x0 x1 y0 y1 : ℤ) : QTree → Bool
  | .out => decide ((sqLo x0 x1 + sqLo y0 y1) * 961 > 578 * 1024)
  | .box idx =>
      let b := boxAt idx
      decide (idx < 256 ∧ 0 < killRound idx ∧ b.x0 ≤ x0 ∧ x1 ≤ b.x1 ∧ b.y0 ≤ y0 ∧ y1 ≤ b.y1)
  | .split q00 q01 q10 q11 =>
      let xm := (x0 + x1) / 2
      let ym := (y0 + y1) / 2
      decide (x0 ≤ xm ∧ xm ≤ x1 ∧ y0 ≤ ym ∧ ym ≤ y1) &&
      checkQTree boxAt killRound x0 xm y0 ym q00 &&
      checkQTree boxAt killRound x0 xm ym y1 q01 &&
      checkQTree boxAt killRound xm x1 y0 ym q10 &&
      checkQTree boxAt killRound xm x1 ym y1 q11

private lemma checkQTree_sound {boxAt : ℕ → Box32} {killRound : ℕ → ℕ} :
    ∀ (qt : QTree) (x0 x1 y0 y1 : ℤ),
      checkQTree boxAt killRound x0 x1 y0 y1 qt = true →
      ∀ z : ℂ, (x0 : ℝ) / 32 ≤ z.re → z.re ≤ (x1 : ℝ) / 32 →
               (y0 : ℝ) / 32 ≤ z.im → z.im ≤ (y1 : ℝ) / 32 →
               ‖z‖ ^ 2 ≤ (578 : ℝ) / 961 →
        ∃ idx : ℕ, idx < 256 ∧ 0 < killRound idx ∧ (boxAt idx).mem z := by
  intro qt
  induction qt with
  | out =>
    intro x0 x1 y0 y1 hchk z hx0 hx1 hy0 hy1 hpar
    unfold checkQTree at hchk
    rw [decide_eq_true_eq] at hchk
    have hx2 := sqLo_le hx0 hx1
    have hy2 := sqLo_le hy0 hy1
    have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hgt : ((578 * 1024 : ℤ) : ℝ) < (((sqLo x0 x1 + sqLo y0 y1) * 961 : ℤ) : ℝ) := by
      exact_mod_cast hchk
    push_cast at hgt
    linarith
  | box idx =>
    intro x0 x1 y0 y1 hchk z hx0 hx1 hy0 hy1 _
    unfold checkQTree at hchk
    dsimp only at hchk
    rw [decide_eq_true_eq] at hchk
    rcases hchk with ⟨hidx, hkr, hbx0, hbx1, hby0, hby1⟩
    refine ⟨idx, hidx, hkr, ?_, ?_, ?_, ?_⟩
    · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hbx0) (by norm_num)) hx0
    · exact le_trans hx1 (div_le_div_of_nonneg_right (by exact_mod_cast hbx1) (by norm_num))
    · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hby0) (by norm_num)) hy0
    · exact le_trans hy1 (div_le_div_of_nonneg_right (by exact_mod_cast hby1) (by norm_num))
  | split q00 q01 q10 q11 ih00 ih01 ih10 ih11 =>
    intro x0 x1 y0 y1 hchk z hx0 hx1 hy0 hy1 hpar
    unfold checkQTree at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨_, h00⟩, h01⟩, h10⟩, h11⟩
    set xm : ℤ := (x0 + x1) / 2
    set ym : ℤ := (y0 + y1) / 2
    rcases le_total z.re ((xm : ℝ) / 32) with hxm | hxm <;>
      rcases le_total z.im ((ym : ℝ) / 32) with hym | hym
    · exact ih00 x0 xm y0 ym h00 z hx0 hxm hy0 hym hpar
    · exact ih01 x0 xm ym y1 h01 z hx0 hxm hym hy1 hpar
    · exact ih10 xm x1 y0 ym h10 z hxm hx1 hy0 hym hpar
    · exact ih11 xm x1 ym y1 h11 z hxm hx1 hym hy1 hpar

/-! ### 5. Certified 228-Box Table, Quadtree, and 11-Round Elimination Data -/

def boxTree : BinTree Box32 :=
  BinTree.of4T
    (BinTree.of8T
      (BinTree.of8 ⟨-28, -24, -8, -4⟩ ⟨-28, -24, -4, 0⟩ ⟨-28, -24, 0, 4⟩ ⟨-28, -24, 4, 8⟩ ⟨-20, -16, -20, -16⟩ ⟨-22, -20, -16, -14⟩ ⟨-22, -20, -14, -12⟩ ⟨-24, -22, -12, -10⟩)
      (BinTree.of8 ⟨-24, -22, -10, -8⟩ ⟨-22, -20, -12, -10⟩ ⟨-22, -20, -10, -8⟩ ⟨-20, -18, -16, -14⟩ ⟨-20, -18, -14, -12⟩ ⟨-18, -16, -16, -14⟩ ⟨-18, -16, -14, -12⟩ ⟨-20, -18, -12, -10⟩)
      (BinTree.of8 ⟨-20, -18, -10, -8⟩ ⟨-18, -16, -12, -10⟩ ⟨-18, -16, -10, -8⟩ ⟨-24, -20, -8, -4⟩ ⟨-24, -20, -4, 0⟩ ⟨-20, -18, -8, -6⟩ ⟨-20, -18, -6, -4⟩ ⟨-18, -16, -8, -6⟩)
      (BinTree.of8 ⟨-18, -16, -6, -4⟩ ⟨-20, -18, -4, -2⟩ ⟨-20, -18, -2, 0⟩ ⟨-18, -17, -4, -3⟩ ⟨-18, -17, -3, -2⟩ ⟨-17, -16, -4, -3⟩ ⟨-17, -16, -3, -2⟩ ⟨-18, -16, -2, 0⟩)
      (BinTree.of8 ⟨-24, -20, 0, 4⟩ ⟨-24, -20, 4, 8⟩ ⟨-20, -18, 0, 2⟩ ⟨-20, -18, 2, 4⟩ ⟨-18, -16, 0, 2⟩ ⟨-18, -17, 2, 3⟩ ⟨-18, -17, 3, 4⟩ ⟨-17, -16, 2, 3⟩)
      (BinTree.of8 ⟨-17, -16, 3, 4⟩ ⟨-20, -18, 4, 6⟩ ⟨-20, -18, 6, 8⟩ ⟨-18, -16, 4, 6⟩ ⟨-18, -16, 6, 8⟩ ⟨-24, -22, 8, 10⟩ ⟨-24, -22, 10, 12⟩ ⟨-22, -20, 8, 10⟩)
      (BinTree.of8 ⟨-22, -20, 10, 12⟩ ⟨-22, -20, 12, 14⟩ ⟨-22, -20, 14, 16⟩ ⟨-20, -18, 8, 10⟩ ⟨-20, -18, 10, 12⟩ ⟨-18, -16, 8, 10⟩ ⟨-18, -16, 10, 12⟩ ⟨-20, -18, 12, 14⟩)
      (BinTree.of8 ⟨-20, -18, 14, 16⟩ ⟨-18, -16, 12, 14⟩ ⟨-18, -16, 14, 16⟩ ⟨-20, -16, 16, 20⟩ ⟨-16, -12, -24, -20⟩ ⟨-16, -14, -20, -18⟩ ⟨-16, -14, -18, -16⟩ ⟨-14, -12, -20, -18⟩))
    (BinTree.of8T
      (BinTree.of8 ⟨-14, -12, -18, -16⟩ ⟨-12, -8, -24, -20⟩ ⟨-12, -10, -20, -18⟩ ⟨-12, -10, -18, -16⟩ ⟨-10, -8, -20, -18⟩ ⟨-10, -8, -18, -16⟩ ⟨-16, -14, -16, -14⟩ ⟨-16, -14, -14, -12⟩)
      (BinTree.of8 ⟨-14, -12, -16, -14⟩ ⟨-14, -12, -14, -12⟩ ⟨-16, -14, -12, -10⟩ ⟨-16, -14, -10, -8⟩ ⟨-14, -12, -12, -10⟩ ⟨-14, -12, -10, -8⟩ ⟨-12, -10, -16, -14⟩ ⟨-12, -10, -14, -12⟩)
      (BinTree.of8 ⟨-10, -8, -16, -14⟩ ⟨-10, -8, -14, -12⟩ ⟨-12, -10, -12, -10⟩ ⟨-12, -10, -10, -8⟩ ⟨-10, -8, -12, -10⟩ ⟨-10, -8, -10, -8⟩ ⟨-16, -14, -8, -6⟩ ⟨-16, -14, -6, -4⟩)
      (BinTree.of8 ⟨-14, -12, -8, -6⟩ ⟨-14, -12, -6, -4⟩ ⟨-16, -14, -4, -2⟩ ⟨-16, -14, -2, 0⟩ ⟨-14, -12, -4, -2⟩ ⟨-14, -12, -2, 0⟩ ⟨-12, -10, -8, -6⟩ ⟨-12, -10, -6, -4⟩)
      (BinTree.of8 ⟨-10, -8, -8, -6⟩ ⟨-10, -8, -6, -4⟩ ⟨-12, -10, -4, -2⟩ ⟨-12, -10, -2, 0⟩ ⟨-10, -8, -4, -2⟩ ⟨-10, -8, -2, 0⟩ ⟨-16, -14, 0, 2⟩ ⟨-16, -14, 2, 4⟩)
      (BinTree.of8 ⟨-14, -12, 0, 2⟩ ⟨-14, -12, 2, 4⟩ ⟨-16, -14, 4, 6⟩ ⟨-16, -14, 6, 8⟩ ⟨-14, -12, 4, 6⟩ ⟨-14, -12, 6, 8⟩ ⟨-12, -10, 0, 2⟩ ⟨-12, -10, 2, 4⟩)
      (BinTree.of8 ⟨-10, -8, 0, 2⟩ ⟨-10, -8, 2, 4⟩ ⟨-12, -10, 4, 6⟩ ⟨-12, -10, 6, 8⟩ ⟨-10, -8, 4, 6⟩ ⟨-10, -8, 6, 8⟩ ⟨-16, -14, 8, 10⟩ ⟨-16, -14, 10, 12⟩)
      (BinTree.of8 ⟨-14, -12, 8, 10⟩ ⟨-14, -12, 10, 12⟩ ⟨-16, -14, 12, 14⟩ ⟨-16, -14, 14, 16⟩ ⟨-14, -12, 12, 14⟩ ⟨-14, -12, 14, 16⟩ ⟨-12, -10, 8, 10⟩ ⟨-12, -10, 10, 12⟩))
    (BinTree.of8T
      (BinTree.of8 ⟨-10, -8, 8, 10⟩ ⟨-10, -8, 10, 12⟩ ⟨-12, -10, 12, 14⟩ ⟨-12, -10, 14, 16⟩ ⟨-10, -8, 12, 14⟩ ⟨-10, -8, 14, 16⟩ ⟨-16, -14, 16, 18⟩ ⟨-16, -14, 18, 20⟩)
      (BinTree.of8 ⟨-14, -12, 16, 18⟩ ⟨-14, -12, 18, 20⟩ ⟨-16, -12, 20, 24⟩ ⟨-12, -10, 16, 18⟩ ⟨-12, -10, 18, 20⟩ ⟨-10, -8, 16, 18⟩ ⟨-10, -8, 18, 20⟩ ⟨-12, -8, 20, 24⟩)
      (BinTree.of8 ⟨-8, 0, -32, -24⟩ ⟨-8, 0, -24, -16⟩ ⟨-8, -6, -16, -14⟩ ⟨-8, -6, -14, -12⟩ ⟨-6, -4, -16, -14⟩ ⟨-6, -4, -14, -12⟩ ⟨-8, -6, -12, -10⟩ ⟨-8, -6, -10, -8⟩)
      (BinTree.of8 ⟨-6, -4, -12, -10⟩ ⟨-6, -4, -10, -8⟩ ⟨-4, 0, -16, -12⟩ ⟨-4, -2, -12, -10⟩ ⟨-4, -2, -10, -8⟩ ⟨-2, 0, -12, -10⟩ ⟨-2, 0, -10, -8⟩ ⟨-8, -6, -8, -6⟩)
      (BinTree.of8 ⟨-8, -6, -6, -4⟩ ⟨-6, -4, -8, -6⟩ ⟨-6, -4, -6, -4⟩ ⟨-8, -6, -4, -2⟩ ⟨-8, -6, -2, 0⟩ ⟨-6, -4, -4, -2⟩ ⟨-6, -4, -2, 0⟩ ⟨-4, -2, -8, -6⟩)
      (BinTree.of8 ⟨-4, -2, -6, -4⟩ ⟨-2, 0, -8, -6⟩ ⟨-2, 0, -6, -4⟩ ⟨-4, 0, -4, 0⟩ ⟨-8, -6, 0, 2⟩ ⟨-8, -6, 2, 4⟩ ⟨-6, -4, 0, 2⟩ ⟨-6, -4, 2, 4⟩)
      (BinTree.of8 ⟨-8, -6, 4, 6⟩ ⟨-8, -6, 6, 8⟩ ⟨-6, -4, 4, 6⟩ ⟨-6, -4, 6, 8⟩ ⟨-4, 0, 0, 4⟩ ⟨-4, -2, 4, 6⟩ ⟨-4, -2, 6, 8⟩ ⟨-2, 0, 4, 6⟩)
      (BinTree.of8 ⟨-2, 0, 6, 8⟩ ⟨-8, -6, 8, 10⟩ ⟨-8, -6, 10, 12⟩ ⟨-6, -4, 8, 10⟩ ⟨-6, -4, 10, 12⟩ ⟨-8, -6, 12, 14⟩ ⟨-8, -6, 14, 16⟩ ⟨-6, -4, 12, 14⟩))
    (BinTree.of8T
      (BinTree.of8 ⟨-6, -4, 14, 16⟩ ⟨-4, -2, 8, 10⟩ ⟨-4, -2, 10, 12⟩ ⟨-2, 0, 8, 10⟩ ⟨-2, 0, 10, 12⟩ ⟨-4, 0, 12, 16⟩ ⟨-8, 0, 16, 24⟩ ⟨-8, 0, 24, 32⟩)
      (BinTree.of8 ⟨0, 8, -32, -24⟩ ⟨0, 8, -24, -16⟩ ⟨0, 8, -16, -8⟩ ⟨0, 4, -8, -4⟩ ⟨0, 4, -4, 0⟩ ⟨4, 8, -8, -4⟩ ⟨4, 8, -4, 0⟩ ⟨0, 4, 0, 4⟩)
      (BinTree.of8 ⟨0, 4, 4, 8⟩ ⟨4, 8, 0, 4⟩ ⟨4, 8, 4, 8⟩ ⟨0, 8, 8, 16⟩ ⟨0, 8, 16, 24⟩ ⟨0, 8, 24, 32⟩ ⟨8, 16, -24, -16⟩ ⟨8, 16, -16, -8⟩)
      (BinTree.of8 ⟨8, 16, -8, 0⟩ ⟨8, 16, 0, 8⟩ ⟨8, 16, 8, 16⟩ ⟨8, 16, 16, 24⟩ ⟨16, 24, -24, -16⟩ ⟨16, 24, -16, -8⟩ ⟨16, 24, -8, 0⟩ ⟨16, 24, 0, 8⟩)
      (BinTree.of8 ⟨16, 24, 8, 16⟩ ⟨16, 24, 16, 24⟩ ⟨24, 32, -8, 0⟩ ⟨24, 32, 0, 8⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩)
      (BinTree.of8 ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩)
      (BinTree.of8 ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩)
      (BinTree.of8 ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩ ⟨32, 32, 32, 32⟩))

def boxAt (i : ℕ) : Box32 := btGet ⟨32, 32, 32, 32⟩ boxTree 8 i

def killRoundTree : BinTree ℕ :=
  BinTree.of4T
    (BinTree.of8T
      (BinTree.of8 2 2 2 2 2 2 2 2)
      (BinTree.of8 2 2 2 2 3 2 4 3)
      (BinTree.of8 2 5 4 2 2 2 2 7)
      (BinTree.of8 3 2 2 2 2 2 2 3)
      (BinTree.of8 2 2 2 2 3 2 2 2)
      (BinTree.of8 2 2 2 3 7 2 2 2)
      (BinTree.of8 2 2 2 2 3 4 5 3)
      (BinTree.of8 2 4 2 2 1 1 2 1))
    (BinTree.of8T
      (BinTree.of8 2 1 1 1 1 1 2 4)
      (BinTree.of8 2 4 6 8 5 7 2 3)
      (BinTree.of8 2 3 5 7 5 6 9 9)
      (BinTree.of8 10 10 9 9 10 10 9 9)
      (BinTree.of8 7 7 9 10 7 9 9 9)
      (BinTree.of8 10 7 9 9 9 9 10 8)
      (BinTree.of8 10 10 7 9 4 7 8 6)
      (BinTree.of8 7 5 4 2 4 2 7 5))
    (BinTree.of8T
      (BinTree.of8 6 5 3 2 3 2 2 1)
      (BinTree.of8 2 1 1 1 1 1 1 1)
      (BinTree.of8 1 1 1 3 1 3 5 6)
      (BinTree.of8 5 6 1 5 6 1 7 7)
      (BinTree.of8 7 9 7 7 9 7 9 9)
      (BinTree.of8 9 9 7 11 10 9 11 5)
      (BinTree.of8 4 7 7 9 11 9 9 7)
      (BinTree.of8 9 6 5 6 5 3 1 3))
    (BinTree.of8T
      (BinTree.of8 1 6 5 7 1 1 1 1)
      (BinTree.of8 1 1 1 8 8 1 1 4)
      (BinTree.of8 8 1 1 1 1 1 1 1)
      (BinTree.of8 1 1 1 1 1 1 1 1)
      (BinTree.of8 1 1 1 1 0 0 0 0)
      (BinTree.of8 0 0 0 0 0 0 0 0)
      (BinTree.of8 0 0 0 0 0 0 0 0)
      (BinTree.of8 0 0 0 0 0 0 0 0))

def killRound (i : ℕ) : ℕ := btGet 0 killRoundTree 8 i

def killInfoTree : BinTree (Bool × Fin 7) :=
  BinTree.of4T
    (BinTree.of8T
      (BinTree.of8 (true, 2) (true, 0) (false, 2) (true, 2) (true, 4) (true, 4) (true, 4) (true, 2))
      (BinTree.of8 (true, 2) (true, 4) (true, 2) (true, 4) (true, 4) (true, 4) (true, 4) (true, 4))
      (BinTree.of8 (true, 4) (true, 4) (true, 4) (true, 2) (true, 2) (true, 4) (true, 2) (true, 4))
      (BinTree.of8 (true, 4) (true, 0) (true, 0) (true, 0) (true, 0) (true, 0) (true, 0) (true, 0))
      (BinTree.of8 (true, 2) (true, 2) (true, 0) (true, 0) (true, 0) (true, 0) (true, 0) (true, 0))
      (BinTree.of8 (true, 0) (true, 2) (true, 3) (true, 3) (true, 3) (true, 2) (false, 2) (true, 2))
      (BinTree.of8 (false, 3) (false, 3) (false, 3) (true, 3) (false, 3) (true, 3) (true, 3) (true, 3))
      (BinTree.of8 (false, 3) (true, 3) (true, 3) (false, 3) (false, 4) (true, 4) (true, 4) (false, 4)))
    (BinTree.of8T
      (BinTree.of8 (true, 4) (false, 4) (false, 4) (true, 4) (false, 4) (false, 4) (true, 4) (true, 4))
      (BinTree.of8 (true, 4) (true, 4) (true, 4) (true, 4) (true, 4) (true, 4) (true, 4) (true, 4))
      (BinTree.of8 (true, 4) (true, 4) (true, 4) (true, 1) (true, 4) (true, 1) (true, 4) (true, 4))
      (BinTree.of8 (true, 1) (true, 1) (true, 1) (true, 1) (true, 1) (true, 1) (false, 4) (false, 4))
      (BinTree.of8 (false, 4) (true, 1) (true, 1) (true, 1) (true, 1) (true, 1) (true, 1) (true, 1))
      (BinTree.of8 (true, 1) (true, 1) (true, 3) (false, 3) (false, 3) (false, 3) (true, 1) (true, 1))
      (BinTree.of8 (true, 1) (true, 1) (false, 3) (false, 3) (false, 3) (false, 3) (true, 3) (true, 3))
      (BinTree.of8 (true, 3) (true, 3) (true, 3) (true, 3) (true, 3) (true, 3) (true, 1) (true, 3)))
    (BinTree.of8T
      (BinTree.of8 (true, 1) (true, 3) (true, 3) (true, 3) (true, 3) (true, 3) (true, 3) (true, 3))
      (BinTree.of8 (true, 3) (false, 3) (false, 3) (true, 3) (false, 3) (false, 3) (false, 3) (false, 3))
      (BinTree.of8 (false, 4) (false, 4) (false, 4) (true, 4) (false, 4) (true, 4) (true, 4) (true, 1))
      (BinTree.of8 (true, 4) (true, 1) (false, 4) (true, 1) (true, 1) (false, 4) (true, 1) (true, 1))
      (BinTree.of8 (true, 1) (true, 1) (true, 1) (true, 1) (true, 1) (true, 1) (true, 1) (false, 4))
      (BinTree.of8 (false, 4) (true, 1) (false, 4) (true, 1) (true, 1) (true, 1) (true, 1) (false, 5))
      (BinTree.of8 (false, 3) (false, 3) (false, 3) (false, 3) (true, 1) (false, 3) (false, 3) (false, 3))
      (BinTree.of8 (true, 1) (true, 1) (true, 3) (true, 1) (true, 3) (true, 3) (false, 3) (true, 3)))
    (BinTree.of8T
      (BinTree.of8 (false, 3) (true, 1) (true, 1) (true, 1) (false, 3) (false, 3) (false, 3) (false, 3))
      (BinTree.of8 (false, 4) (false, 4) (false, 4) (true, 1) (true, 1) (false, 4) (false, 6) (true, 1))
      (BinTree.of8 (true, 1) (false, 5) (false, 3) (false, 3) (false, 3) (false, 3) (false, 4) (false, 4))
      (BinTree.of8 (false, 6) (false, 5) (false, 3) (false, 3) (false, 4) (false, 6) (false, 6) (false, 5))
      (BinTree.of8 (false, 5) (false, 3) (false, 6) (false, 5) (false, 0) (false, 0) (false, 0) (false, 0))
      (BinTree.of8 (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0))
      (BinTree.of8 (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0))
      (BinTree.of8 (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0) (false, 0)))

def killInfo (i : ℕ) : Bool × Fin 7 := btGet (false, 0) killInfoTree 8 i

def qTreeRoot : QTree :=
  (.split
  (.split
    (.split
      .out
      .out
      .out
      (.split .out .out .out (.box 4)))
    (.split
      .out
      (.split .out .out (.box 0) (.box 1))
      (.split (.split .out .out (.box 5) (.box 6)) (.split (.box 7) (.box 8) (.box 9) (.box 10)) (.split (.box 11) (.box 12) (.box 13) (.box 14)) (.split (.box 15) (.box 16) (.box 17) (.box 18)))
      (.split (.box 19) (.box 20) (.split (.box 21) (.box 22) (.box 23) (.box 24)) (.split (.box 25) (.box 26) (.split (.box 27) (.box 28) (.box 29) (.box 30)) (.box 31))))
    (.split
      .out
      (.split (.box 60) (.split (.box 61) (.box 62) (.box 63) (.box 64)) (.box 65) (.split (.box 66) (.box 67) (.box 68) (.box 69)))
      (.box 144)
      (.box 145))
    (.split
      (.split (.split (.box 70) (.box 71) (.box 72) (.box 73)) (.split (.box 74) (.box 75) (.box 76) (.box 77)) (.split (.box 78) (.box 79) (.box 80) (.box 81)) (.split (.box 82) (.box 83) (.box 84) (.box 85)))
      (.split (.split (.box 86) (.box 87) (.box 88) (.box 89)) (.split (.box 90) (.box 91) (.box 92) (.box 93)) (.split (.box 94) (.box 95) (.box 96) (.box 97)) (.split (.box 98) (.box 99) (.box 100) (.box 101)))
      (.split (.split (.box 146) (.box 147) (.box 148) (.box 149)) (.split (.box 150) (.box 151) (.box 152) (.box 153)) (.box 154) (.split (.box 155) (.box 156) (.box 157) (.box 158)))
      (.split (.split (.box 159) (.box 160) (.box 161) (.box 162)) (.split (.box 163) (.box 164) (.box 165) (.box 166)) (.split (.box 167) (.box 168) (.box 169) (.box 170)) (.box 171))))
  (.split
    (.split
      (.split .out .out (.box 2) (.box 3))
      .out
      (.split (.box 32) (.box 33) (.split (.box 34) (.box 35) (.box 36) (.split (.box 37) (.box 38) (.box 39) (.box 40))) (.split (.box 41) (.box 42) (.box 43) (.box 44)))
      (.split (.split (.box 45) (.box 46) (.box 47) (.box 48)) (.split .out .out (.box 49) (.box 50)) (.split (.box 51) (.box 52) (.box 53) (.box 54)) (.split (.box 55) (.box 56) (.box 57) (.box 58))))
    (.split
      .out
      .out
      (.split .out .out (.box 59) .out)
      .out)
    (.split
      (.split (.split (.box 102) (.box 103) (.box 104) (.box 105)) (.split (.box 106) (.box 107) (.box 108) (.box 109)) (.split (.box 110) (.box 111) (.box 112) (.box 113)) (.split (.box 114) (.box 115) (.box 116) (.box 117)))
      (.split (.split (.box 118) (.box 119) (.box 120) (.box 121)) (.split (.box 122) (.box 123) (.box 124) (.box 125)) (.split (.box 126) (.box 127) (.box 128) (.box 129)) (.split (.box 130) (.box 131) (.box 132) (.box 133)))
      (.split (.split (.box 172) (.box 173) (.box 174) (.box 175)) (.split (.box 176) (.box 177) (.box 178) (.box 179)) (.box 180) (.split (.box 181) (.box 182) (.box 183) (.box 184)))
      (.split (.split (.box 185) (.box 186) (.box 187) (.box 188)) (.split (.box 189) (.box 190) (.box 191) (.box 192)) (.split (.box 193) (.box 194) (.box 195) (.box 196)) (.box 197)))
    (.split
      (.split (.split (.box 134) (.box 135) (.box 136) (.box 137)) (.box 138) (.split (.box 139) (.box 140) (.box 141) (.box 142)) (.box 143))
      .out
      (.box 198)
      (.box 199)))
  (.split
    (.split
      (.box 200)
      (.box 201)
      .out
      (.box 214))
    (.split
      (.box 202)
      (.split (.box 203) (.box 204) (.box 205) (.box 206))
      (.box 215)
      (.box 216))
    (.split
      .out
      (.box 220)
      .out
      .out)
    (.split
      (.box 221)
      (.box 222)
      .out
      (.box 226)))
  (.split
    (.split
      (.split (.box 207) (.box 208) (.box 209) (.box 210))
      (.box 211)
      (.box 217)
      (.box 218))
    (.split
      (.box 212)
      (.box 213)
      (.box 219)
      .out)
    (.split
      (.box 223)
      (.box 224)
      (.box 227)
      .out)
    (.split
      (.box 225)
      .out
      .out
      .out)))

private theorem check_disc_cover : checkQTree boxAt killRound (-32) 32 (-32) 32 qTreeRoot = true := by decide

private theorem check_killRound_le_11 : allPow2 8 0 (fun i => decide (killRound i ≤ 11)) = true := by decide

def lrZ : Arr11 ℤ × Arr11 ℤ := (Arr11.zero, Arr11.zero)
def lrZ1 : BinTree (Arr11 ℤ × Arr11 ℤ) := .leaf lrZ
def lrZ2 : BinTree (Arr11 ℤ × Arr11 ℤ) := .node lrZ1 lrZ1
def lrZ4 : BinTree (Arr11 ℤ × Arr11 ℤ) := .node lrZ2 lrZ2
def lrZ8 : BinTree (Arr11 ℤ × Arr11 ℤ) := .node lrZ4 lrZ4
def lrZ16 : BinTree (Arr11 ℤ × Arr11 ℤ) := .node lrZ8 lrZ8
def lrZ32 : BinTree (Arr11 ℤ × Arr11 ℤ) := .node lrZ16 lrZ16
def lrZ64 : BinTree (Arr11 ℤ × Arr11 ℤ) := .node lrZ32 lrZ32
def lrZ128 : BinTree (Arr11 ℤ × Arr11 ℤ) := .node lrZ64 lrZ64

def checkKilledAt (r : ℕ) (hull : List Pt32) (lrTbl : BinTree (Arr11 ℤ × Arr11 ℤ)) (i : ℕ) : Bool :=
  let info := killInfo i
  let lr_i := btGet lrZ lrTbl 8 i
  if !info.1 then
    checkP5R info.2 (boxAt i) hull &&
    allPow2 8 0 (fun j => !(r < killRound j) ||
      edgeKilledFast (boxAt j) (boxAt i) (btGet lrZ lrTbl 8 j).1 lr_i.2)
  else
    checkP5L info.2 (boxAt i) hull &&
    allPow2 8 0 (fun j => !(r < killRound j) ||
      edgeKilledFast (boxAt i) (boxAt j) lr_i.1 (btGet lrZ lrTbl 8 j).2)

def hull_0 : List Pt32 := [(-28, -8), (-20, -20), (-8, -32), (8, -32), (24, -24), (32, -8), (32, 8), (24, 24), (8, 32), (-8, 32), (-20, 20), (-28, 8)]

def lrTbl_0 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-314453125,-39550782,-155273438,-105468750,-533935547,-281250000,-164062500⟩, ⟨1687500000,1828125000,1625000000,1695312500,1698974609,1746582031,1844726562,1894531250,1871582031,1753662109,1595947265⟩)
        (⟨0,0,0,0,-314453125,-2197266,-92041016,-83740235,-435180665,-355895997,-241821290⟩, ⟨1734375000,1781250000,1648437500,1671875000,1700073242,1779541015,1907958984,1916259765,1834655761,1794738769,1701110839⟩)
        (⟨0,0,0,0,-314453125,-2197266,-83740235,-92041016,-355895997,-435180665,-342407227⟩, ⟨1781250000,1734375000,1671875000,1648437500,1700073242,1779541015,1916259765,1907958984,1794738769,1834655761,1799743652⟩)
        (⟨0,0,0,0,-314453125,-39550782,-105468750,-155273438,-281250000,-533935547,-446777344⟩, ⟨1828125000,1687500000,1695312500,1625000000,1698974609,1746582031,1894531250,1844726562,1753662109,1871582031,1876953125⟩)
        (⟨0,0,0,0,-224609375,-144653321,-251464844,-145996094,-698120118,30090332,127075195⟩, ⟨1609375000,2031250000,1648437500,1859375000,1782165527,1726684570,1748535156,1854003906,2029479980,1678466796,1330688476⟩)
        (⟨0,0,0,0,-247070313,-41259766,-159179688,-67871094,-630615235,-8422852,98876953⟩, ⟨1640625000,1992187500,1648437500,1824218750,1762573241,1781494140,1840820312,1932128906,2001831054,1709960937,1444091796⟩)
        (⟨0,0,0,0,-247070313,-10650635,-121215821,-54138184,-581329346,-37124635,74615478⟩, ⟨1664062500,1968750000,1660156250,1812500000,1763473510,1808502197,1878784179,1945861816,1984725952,1731628417,1510528563⟩)
        (⟨0,0,0,0,-269531250,-11871339,-115051270,-59753418,-564147950,-99563600,13275146⟩, ⟨1671875000,1929687500,1648437500,1777343750,1741867065,1789215087,1884948730,1940246582,1954574584,1739349365,1541564940⟩))
      (BinTree.of8
        (⟨0,0,0,0,-269531250,11474608,-93261719,-37597657,-511352540,-134277344,-20507813⟩, ⟨1695312500,1906250000,1660156250,1765625000,1742553710,1809814453,1906738281,1962402343,1936279296,1760620117,1600463867⟩)
        (⟨0,0,0,0,-247070313,6469726,-89111329,-37841797,-530944825,-65185547,42480468⟩, ⟨1687500000,1945312500,1671875000,1800781250,1763977050,1823608398,1910888671,1962158203,1967712402,1752502441,1566955566⟩)
        (⟨0,0,0,0,-247070313,26702880,-69885254,-18981934,-479461670,-100997926,6988525⟩, ⟨1710937500,1921875000,1683593750,1789062500,1764572143,1841461181,1930114746,1981018066,1949417114,1773559570,1624176024⟩)
        (⟨0,0,0,0,-224609375,-33294679,-140869141,-47607422,-595886231,23696898,123687744⟩, ⟨1656250000,2007812500,1671875000,1847656250,1784378051,1806732177,1859130859,1952392578,2014755249,1722564697,1465393065⟩)
        (⟨0,0,0,0,-224609375,1464843,-106689454,-31494141,-547912599,-6591797,97045898⟩, ⟨1679687500,1984375000,1683593750,1835937500,1785400390,1837402343,1893310546,1968505859,1997375488,1744445800,1529602050⟩)
        (⟨0,0,0,0,-202148438,-26367188,-124023438,-38085938,-562255860,54443359,147949218⟩, ⟨1671875000,2023437500,1695312500,1871093750,1806152343,1831054687,1875976562,1961914062,2027587890,1735107421,1486083984⟩)
        (⟨0,0,0,0,-202148438,4241943,-93627930,-11413575,-515594483,23300170,118927001⟩, ⟨1695312500,2000000000,1707031250,1859375000,1807052611,1858062744,1906372070,1988586425,2009933471,1756713867,1548065185⟩)
        (⟨0,0,0,0,-224609375,21697997,-71044922,-18493653,-498840333,-36239625,70037841⟩, ⟨1703125000,1960937500,1695312500,1824218750,1785995483,1855255126,1928955078,1981506347,1980087280,1765472412,1590759276⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-224609375,38818358,-49804688,-2929688,-448669435,-69030762,32836914⟩, ⟨1726562500,1937500000,1707031250,1812500000,1786499023,1870361328,1950195312,1997070312,1962341308,1786315917,1646301269⟩)
        (⟨0,0,0,0,-202148438,33813476,-61767579,-1708985,-467834474,-7934571,90454101⟩, ⟨1718750000,1976562500,1718750000,1847656250,1807922362,1884155273,1938232421,1998291015,1992370605,1778259277,1610656738⟩)
        (⟨0,0,0,0,-202148438,47821044,-33020020,10559082,-418975831,-38528443,57037353⟩, ⟨1742187500,1953125000,1730468750,1835937500,1808334350,1896514892,1966979980,2010559082,1974899291,1798889160,1666839599⟩)
        (⟨0,0,0,0,-269531250,-5981446,-103759766,-52490235,-462158204,-212951661,-103637696⟩, ⟨1718750000,1859375000,1671875000,1742187500,1743103027,1812622070,1896240234,1947509765,1898132324,1781066894,1654052734⟩)
        (⟨0,0,0,0,-269531250,37597656,-40039063,-34179688,-365966797,-284179688,-180175782⟩, ⟨1765625000,1812500000,1695312500,1718750000,1744384765,1851074218,1959960937,1965820312,1861572265,1821777343,1757324218⟩)
        (⟨0,0,0,0,-224609375,59051513,-29846192,15197753,-397399903,-104629518,-2716065⟩, ⟨1750000000,1914062500,1718750000,1800781250,1787094116,1888214111,1970153808,2015197753,1943893432,1807342529,1703430175⟩)
        (⟨0,0,0,0,-224609375,82397460,-6591797,32226562,-348327638,-138916016,-36621094⟩, ⟨1773437500,1890625000,1730468750,1789062500,1787780761,1908813476,1993408203,2032226562,1925659179,1827819824,1759582519⟩)
        (⟨0,0,0,0,-202148438,64941406,-15625000,25390625,-369018556,-75073243,19775390⟩, ⟨1765625000,1929687500,1742187500,1824218750,1808837890,1911621093,1984375000,2025390625,1956420898,1819702148,1722290039⟩))
      (BinTree.of8
        (⟨0,0,0,0,-202148438,85174560,5065917,42785644,-318634034,-110458375,-15838624⟩, ⟨1789062500,1906250000,1753906250,1812500000,1809432982,1929473876,2005065917,2042785644,1938003540,1840469360,1779327392⟩)
        (⟨0,0,0,0,-224609375,98999022,19958496,35339355,-302307129,-176559449,-79559327⟩, ⟨1796875000,1867187500,1742187500,1777343750,1788269042,1923461914,2019958496,2035339355,1907058715,1847854614,1808456420⟩)
        (⟨0,0,0,0,-224609375,107299804,33935546,42236328,-255920411,-216674805,-120239258⟩, ⟨1820312500,1843750000,1753906250,1765625000,1788513183,1930786132,2033935546,2042236328,1888000488,1868164062,1859619140⟩)
        (⟨0,0,0,0,-202148438,125030517,44784545,65841674,-272262574,-124706270,-31791688⟩, ⟨1812500000,1894531250,1765625000,1806640625,1810073852,1955535888,2044784545,2065841674,1929492950,1860584259,1831447600⟩)
        (⟨0,0,0,0,-202148438,127105712,55908202,67138671,-249374390,-145553589,-53344727⟩, ⟨1824218750,1882812500,1771484375,1800781250,1810134887,1957366942,2055908202,2067138671,1919830322,1870590209,1855850219⟩)
        (⟨0,0,0,0,-190917969,126159667,48095703,70190429,-258331300,-110473633,-21179200⟩, ⟨1820312500,1902343750,1777343750,1818359375,1820892333,1965637207,2048095703,2070190429,1935638427,1866760253,1840637207⟩)
        (⟨0,0,0,0,-190917969,127975463,59860228,71121215,-235603334,-131389619,-42915345⟩, ⟨1832031250,1890625000,1783203125,1812500000,1820945738,1967239379,2059860228,2071121215,1925960540,1876743316,1864879607⟩)
        (⟨0,0,0,0,-202148438,111633300,45349121,52307128,-226699830,-187179566,-98052979⟩, ⟨1835937500,1859375000,1777343750,1789062500,1810211181,1952819824,2045349121,2052307128,1900436401,1880630493,1879074096⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-269531250,37597656,-34179688,-40039063,-284179688,-365966797,-278320313⟩, ⟨1812500000,1765625000,1718750000,1695312500,1744384765,1851074218,1965820312,1959960937,1821777343,1861572265,1854248046⟩)
        (⟨0,0,0,0,-269531250,-5981446,-52490235,-103759766,-212951661,-462158204,-386230469⟩, ⟨1859375000,1718750000,1742187500,1671875000,1743103027,1812622070,1947509765,1896240234,1781066894,1898132324,1927429199⟩)
        (⟨0,0,0,0,-224609375,107299804,42236328,33935546,-216674805,-255920411,-171386719⟩, ⟨1843750000,1820312500,1765625000,1753906250,1788513183,1930786132,2042236328,2033935546,1868164062,1888000488,1908874511⟩)
        (⟨0,0,0,0,-224609375,98999022,35339355,19958496,-176559449,-302307129,-222564698⟩, ⟨1867187500,1796875000,1777343750,1742187500,1788269042,1923461914,2035339355,2019958496,1847854614,1907058715,1949783325⟩)
        (⟨0,0,0,0,-202148438,111633300,52307128,45349121,-187179566,-226699830,-148223877⟩, ⟨1859375000,1835937500,1789062500,1777343750,1810211181,1952819824,2052307128,2045349121,1880630493,1900436401,1927719116⟩)
        (⟨0,0,0,0,-202148438,127105712,67138671,55908202,-145553589,-249374390,-172943116⟩, ⟨1882812500,1824218750,1800781250,1771484375,1810134887,1957366942,2067138671,2055908202,1870590209,1919830322,1973449706⟩)
        (⟨0,0,0,0,-202148438,125030517,65841674,44784545,-124706270,-272262574,-197364808⟩, ⟨1894531250,1812500000,1806640625,1765625000,1810073852,1955535888,2065841674,2044784545,1860584259,1929492950,1995044708⟩)
        (⟨0,0,0,0,-190917969,127975463,71121215,59860228,-131389619,-235603334,-162117005⟩, ⟨1890625000,1832031250,1812500000,1783203125,1820945738,1967239379,2071121215,2059860228,1876743316,1925960540,1982189177⟩))
      (BinTree.of8
        (⟨0,0,0,0,-190917969,126159667,70190429,48095703,-110473633,-258331300,-186401368⟩, ⟨1902343750,1820312500,1818359375,1777343750,1820892333,1965637207,2070190429,2048095703,1866760253,1935638427,2003936767⟩)
        (⟨0,0,0,0,-224609375,82397460,32226562,-6591797,-138916016,-348327638,-272094727⟩, ⟨1890625000,1773437500,1789062500,1730468750,1787780761,1908813476,2032226562,1993408203,1827819824,1925659179,1989990233⟩)
        (⟨0,0,0,0,-224609375,59051513,15197753,-29846192,-104629518,-397399903,-331176758⟩, ⟨1914062500,1750000000,1800781250,1718750000,1787094116,1888214111,2015197753,1970153808,1807342529,1943893432,2024215698⟩)
        (⟨0,0,0,0,-202148438,85174560,42785644,5065917,-110458375,-318634034,-250915528⟩, ⟨1906250000,1789062500,1812500000,1753906250,1809432982,1929473876,2042785644,2005065917,1840469360,1938003540,2007766723⟩)
        (⟨0,0,0,0,-202148438,64941406,25390625,-15625000,-75073243,-369018556,-308349610⟩, ⟨1929687500,1765625000,1824218750,1742187500,1808837890,1911621093,2025390625,1984375000,1819702148,1956420898,2043579101⟩)
        (⟨0,0,0,0,-269531250,11474608,-37597657,-93261719,-134277344,-511352540,-442626954⟩, ⟨1906250000,1695312500,1765625000,1660156250,1742553710,1809814453,1962402343,1906738281,1760620117,1936279296,2013183593⟩)
        (⟨0,0,0,0,-269531250,-11871339,-59753418,-115051270,-99563600,-564147950,-501586915⟩, ⟨1929687500,1671875000,1777343750,1648437500,1741867065,1789215087,1940246582,1884948730,1739349365,1954574584,2047592163⟩)
        (⟨0,0,0,0,-247070313,26702880,-18981934,-69885254,-100997926,-479461670,-414733887⟩, ⟨1921875000,1710937500,1789062500,1683593750,1764572143,1841461181,1981018066,1930114746,1773559570,1949417114,2037490844⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-247070313,6469726,-37841797,-89111329,-65185547,-530944825,-472045899⟩, ⟨1945312500,1687500000,1800781250,1671875000,1763977050,1823608398,1962158203,1910888671,1752502441,1967712402,2073486327⟩)
        (⟨0,0,0,0,-247070313,-10650635,-54138184,-121215821,-37124635,-581329346,-533142090⟩, ⟨1968750000,1664062500,1812500000,1660156250,1763473510,1808502197,1945861816,1878784179,1731628417,1984725952,2101211547⟩)
        (⟨0,0,0,0,-247070313,-41259766,-67871094,-159179688,-8422852,-630615235,-600097657⟩, ⟨1992187500,1640625000,1824218750,1648437500,1762573241,1781494140,1932128906,1840820312,1709960937,2001831054,2126098632⟩)
        (⟨0,0,0,0,-224609375,38818358,-2929688,-49804688,-69030762,-448669435,-388549805⟩, ⟨1937500000,1726562500,1812500000,1707031250,1786499023,1870361328,1997070312,1950195312,1786315917,1962341308,2060119628⟩)
        (⟨0,0,0,0,-224609375,21697997,-18493653,-71044922,-36239625,-498840333,-444213868⟩, ⟨1960937500,1703125000,1824218750,1695312500,1785995483,1855255126,1981506347,1928955078,1765472412,1980087280,2094497680⟩)
        (⟨0,0,0,0,-202148438,47821044,10559082,-33020020,-38528443,-418975831,-364074708⟩, ⟨1953125000,1742187500,1835937500,1730468750,1808334350,1896514892,2010559082,1966979980,1798889160,1974899291,2081069946⟩)
        (⟨0,0,0,0,-202148438,33813476,-1708985,-61767579,-7934571,-467834474,-423706055⟩, ⟨1976562500,1718750000,1847656250,1718750000,1807922362,1884155273,1998291015,1938232421,1778259277,1992370605,2111389159⟩)
        (⟨0,0,0,0,-224609375,1464843,-31494141,-106689454,-6591797,-547912599,-509643555⟩, ⟨1984375000,1679687500,1835937500,1683593750,1785400390,1837402343,1968505859,1893310546,1744445800,1997375488,2121032714⟩))
      (BinTree.of8
        (⟨0,0,0,0,-224609375,-33294679,-47607422,-140869141,23696898,-595886231,-574340821⟩, ⟨2007812500,1656250000,1847656250,1671875000,1784378051,1806732177,1952392578,1859130859,1722564697,2014755249,2148208618⟩)
        (⟨0,0,0,0,-202148438,4241943,-11413575,-93627930,23300170,-515594483,-486877442⟩, ⟨2000000000,1695312500,1859375000,1707031250,1807052611,1858062744,1988586425,1906372070,1756713867,2009933471,2140213012⟩)
        (⟨0,0,0,0,-202148438,-26367188,-38085938,-124023438,54443359,-562255860,-549316407⟩, ⟨2023437500,1671875000,1871093750,1695312500,1806152343,1831054687,1961914062,1875976562,1735107421,2027587890,2169677733⟩)
        (⟨0,0,0,0,-224609375,-144653321,-145996094,-251464844,30090332,-698120118,-707763672⟩, ⟨2031250000,1609375000,1859375000,1648437500,1782165527,1726684570,1854003906,1748535156,1678466796,2029479980,2150207519⟩)
        (⟨0,0,0,0,-179687500,-237670899,-319335938,-219726563,-769714356,133056640,212402343⟩, ⟨1593750000,2109375000,1671875000,1929687500,1822570800,1681030273,1680664062,1780273437,2086791992,1661407470,1250183105⟩)
        (⟨0,0,0,0,-179687500,-105560304,-201904297,-95947266,-648239136,130203246,222534179⟩, ⟨1640625000,2085937500,1695312500,1917968750,1825393676,1779388427,1798095703,1904052734,2074127197,1705108642,1388488769⟩)
        (⟨0,0,0,0,-179687500,-62500001,-159179688,-57617188,-589965821,104736328,200683593⟩, ⟨1664062500,2062500000,1707031250,1906250000,1826660156,1817382812,1840820312,1942382812,2057373046,1726318359,1447021484⟩)
        (⟨0,0,0,0,-157226563,-106933594,-192138672,-94970704,-624725343,158508300,240356445⟩, ⟨1656250000,2101562500,1718750000,1941406250,1846923827,1796386718,1807861328,1905029296,2086242675,1717864990,1407989501⟩)))))
      (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-157226563,-68023682,-153442383,-60424805,-567871094,131301879,216247558⟩, ⟨1679687500,2078125000,1730468750,1929687500,1848068236,1830718994,1846557617,1939575195,2069213867,1739013671,1468719481⟩)
        (⟨0,0,0,0,-134765625,-220703125,-295410157,-198242188,-723266602,178955078,240722656⟩, ⟨1625000000,2140625000,1718750000,1976562500,1866210937,1732421875,1704589843,1801757812,2109619140,1683227539,1264770507⟩)
        (⟨0,0,0,0,-134765625,-107269288,-181884766,-92529297,-600692750,181823729,258911132⟩, ⟨1671875000,2117187500,1742187500,1964843750,1868484497,1814300537,1818115234,1907470703,2097503662,1729156494,1414901732⟩)
        (⟨0,0,0,0,-134765625,-72509767,-147216797,-61767579,-545257569,158142089,232543945⟩, ⟨1695312500,2093750000,1753906250,1953125000,1869506835,1844970703,1852783203,1938232421,2080993652,1751129150,1483123779⟩)
        (⟨0,0,0,0,-112304688,-106567383,-176269532,-88623047,-579925538,202697753,267700195⟩, ⟨1687500000,2132812500,1765625000,1988281250,1890075683,1833129882,1823730468,1911376953,2108581542,1739776611,1420013427⟩)
        (⟨0,0,0,0,-112304688,-75958252,-140502930,-61645508,-522125245,177703856,245300292⟩, ⟨1710937500,2109375000,1777343750,1976562500,1890975951,1860137939,1859497070,1938354492,2091857910,1761886596,1486785888⟩)
        (⟨0,0,0,0,-179687500,-20477296,-116943360,-29052735,-532211304,78994750,171661376⟩, ⟨1687500000,2039062500,1718750000,1894531250,1827896118,1854461669,1883056640,1970947265,2040328979,1747589111,1506164550⟩)
        (⟨0,0,0,0,-179687500,5981444,-82031250,-5859375,-484375001,52551269,140258789⟩, ⟨1710937500,2015625000,1730468750,1882812500,1828674316,1877807617,1917968750,1994140625,2022399902,1768920898,1565917968⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,-30151368,-115234375,-27343750,-511535646,103820800,191406250⟩, ⟨1703125000,2054687500,1742187500,1917968750,1849182128,1864135742,1884765625,1972656250,2052124023,1760009765,1525634765⟩)
        (⟨0,0,0,0,-157226563,6683349,-77514649,-1342774,-455718995,76065062,161041259⟩, ⟨1726562500,2031250000,1753906250,1906250000,1850265502,1896636962,1922485351,1998657226,2034774780,1781066894,1583160399⟩)
        (⟨0,0,0,0,-179687500,33477782,-53955079,12512207,-437927247,19729613,109405517⟩, ⟨1734375000,1992187500,1742187500,1871093750,1829483032,1902069091,1946044921,2012512207,2004562377,1790313720,1626281737⟩)
        (⟨0,0,0,0,-179687500,53710937,-24414063,21484375,-390380860,-12451172,79101562⟩, ⟨1757812500,1968750000,1753906250,1859375000,1830078125,1919921875,1975585937,2021484375,1986816406,1811279296,1685791015⟩)
        (⟨0,0,0,0,-157226563,30029296,-47607422,18310546,-409118653,46752929,127807617⟩, ⟨1750000000,2007812500,1765625000,1894531250,1850952147,1917236328,1952392578,2018310546,2016662597,1802185058,1641296386⟩)
        (⟨0,0,0,0,-157226563,54412841,-21850586,29846191,-362884522,12985228,95123291⟩, ⟨1773437500,1984375000,1777343750,1882812500,1851669311,1938751220,1978149414,2029846191,1998641967,1823364257,1700042724⟩)
        (⟨0,0,0,0,-134765625,-38787843,-113037110,-32470704,-490341187,128921508,205444335⟩, ⟨1718750000,2070312500,1765625000,1941406250,1870498657,1874725341,1886962890,1967529296,2063751220,1772369384,1544494628⟩)
        (⟨0,0,0,0,-134765625,-6103517,-79345704,-4638672,-435943605,99426269,177612304⟩, ⟨1742187500,2046875000,1777343750,1929687500,1871459960,1903564453,1920654296,1995361328,2046325683,1793151855,1599792480⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,-46386719,-110351563,-36132813,-468627931,151611328,220214843⟩, ⟨1734375000,2085937500,1789062500,1964843750,1891845702,1886230468,1889648437,1963867187,2074951171,1783813476,1552124023⟩)
        (⟨0,0,0,0,-112304688,-17852784,-80688477,-12084961,-415649415,123062133,190124511⟩, ⟨1757812500,2062500000,1800781250,1953125000,1892684936,1911407470,1919311523,1987915039,2057739257,1805175781,1614860534⟩)
        (⟨0,0,0,0,-134765625,25543212,-46142579,18310546,-382064820,69656371,145660400⟩, ⟨1765625000,2023437500,1789062500,1917968750,1872390747,1931488037,1953857421,2018310546,2028671264,1813995361,1655700683⟩)
        (⟨0,0,0,0,-134765625,45776366,-20751954,34423828,-336486817,37780761,110595703⟩, ⟨1789062500,2000000000,1800781250,1906250000,1872985839,1949340820,1979248046,2034423828,2010375976,1834899902,1712219238⟩)
        (⟨0,0,0,0,-112304688,9643554,-51513672,10498046,-363189698,91552734,159301757⟩, ⟨1781250000,2039062500,1812500000,1941406250,1893493651,1935668945,1948486328,2010498046,2039978027,1825744628,1669494628⟩)
        (⟨0,0,0,0,-112304688,36102294,-22827149,29907226,-311248780,59768676,125518798⟩, ⟨1804687500,2015625000,1824218750,1929687500,1894271850,1959014892,1977172851,2029907226,2022018432,1846374511,1723785399⟩)
        (⟨0,0,0,0,-179687500,67718505,-4699708,33020019,-341735840,-46829225,40618896⟩, ⟨1781250000,1945312500,1765625000,1847656250,1830490112,1932281494,1995300292,2033020019,1968734741,1831878662,1739562987⟩)
        (⟨0,0,0,0,-179687500,84838866,13427734,47119140,-291992188,-83312989,3295898⟩, ⟨1804687500,1921875000,1777343750,1835937500,1830993652,1947387695,2013427734,2047119140,1950134277,1852661132,1794921875⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,67382812,2929687,38085937,-315551759,-20141602,59814453⟩, ⟨1796875000,1960937500,1789062500,1871093750,1852050780,1950195312,2002929687,2038085937,1980712890,1843872070,1755249023⟩)
        (⟨0,0,0,0,-157226563,81390380,18493652,48889160,-267120362,-57479859,20782470⟩, ⟨1820312500,1937500000,1800781250,1859375000,1852462768,1962554931,2018493652,2048889160,1962051391,1864440917,1808929442⟩)
        (⟨0,0,0,0,-179687500,105072020,34851074,54626464,-245788575,-118759156,-35980225⟩, ⟨1828125000,1898437500,1789062500,1824218750,1831588745,1965240478,2034851074,2054626464,1931747436,1872695922,1846359252⟩)
        (⟨0,0,0,0,-179687500,111816405,52734375,58593750,-199462892,-159423829,-78125000⟩, ⟨1851562500,1875000000,1800781250,1812500000,1831787109,1971191406,2052734375,2058593750,1912597656,1892822265,1896240234⟩)
        (⟨0,0,0,0,-157226563,98510742,37353515,58593750,-219909669,-93750000,-17578125⟩, ⟨1843750000,1914062500,1812500000,1847656250,1852966308,1977661132,2037353515,2058593750,1943481445,1884704589,1861877441⟩)
        (⟨0,0,0,0,-157226563,107849121,56091308,61096191,-174224854,-133407594,-60455323⟩, ⟨1867187500,1890625000,1824218750,1835937500,1853240966,1985900878,2056091308,2061096191,1924484252,1904739379,1911117553⟩)
        (⟨0,0,0,0,-134765625,63934325,2685546,40588378,-290466309,3067016,76080322⟩, ⟨1812500000,1976562500,1812500000,1894531250,1873519897,1965362548,2002685546,2040588378,1992172241,1855682373,1769348144⟩)
        (⟨0,0,0,0,-134765625,74829101,20263671,48095703,-243347169,-32958985,36621093⟩, ⟨1835937500,1953125000,1824218750,1882812500,1873840332,1974975585,2020263671,2048095703,1973754882,1876037597,1821350097⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,53222656,-1464844,40527343,-266479493,25634765,88623046⟩, ⟨1828125000,1992187500,1835937500,1917968750,1894775390,1974121093,1998535156,2040527343,2003540039,1867065429,1778686523⟩)
        (⟨0,0,0,0,-112304688,65155029,18737792,44738769,-220672608,-10025025,50811767⟩, ⟨1851562500,1968750000,1847656250,1906250000,1895126342,1984649658,2018737792,2044738769,1985153198,1887451171,1832183837⟩)
        (⟨0,0,0,0,-134765625,88836669,36560058,58166503,-195617676,-70327760,-2471924⟩, ⟨1859375000,1929687500,1835937500,1871093750,1874252319,1987335205,2036560058,2058166503,1955001831,1896438598,1874938964⟩)
        (⟨0,0,0,0,-134765625,99731444,55419921,59814453,-150573731,-109130860,-45043946⟩, ⟨1882812500,1906250000,1847656250,1859375000,1874572753,1996948242,2055419921,2059814453,1936096191,1916381835,1923706054⟩)
        (⟨0,0,0,0,-112304688,76049804,32470703,51513671,-173767091,-48217774,10009765⟩, ⟨1875000000,1945312500,1859375000,1894531250,1895446776,1994262695,2032470703,2051513671,1966308593,1907775878,1884094238⟩)
        (⟨0,0,0,0,-112304688,87463378,49499511,54748535,-128509522,-86593629,-31890870⟩, ⟨1898437500,1921875000,1871093750,1882812500,1895782470,2004333496,2049499511,2054748535,1947433471,1927749633,1934005736⟩)
        (⟨0,0,0,0,-179687500,111816405,58593750,52734375,-159423829,-199462892,-127441407⟩, ⟨1875000000,1851562500,1812500000,1800781250,1831787109,1971191406,2058593750,2052734375,1892822265,1912597656,1944335937⟩)
        (⟨0,0,0,0,-179687500,105072020,54626464,34851074,-118759156,-245788575,-177520752⟩, ⟨1898437500,1828125000,1824218750,1789062500,1831588745,1965240478,2054626464,2034851074,1872695922,1931747436,1986465454⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,107849121,61096191,56091308,-133407594,-174224854,-109039307⟩, ⟨1890625000,1867187500,1835937500,1824218750,1853240966,1985900878,2061096191,2056091308,1904739379,1924484252,1958724975⟩)
        (⟨0,0,0,0,-157226563,98510742,58593750,37353515,-93750000,-219909669,-158569336⟩, ⟨1914062500,1843750000,1847656250,1812500000,1852966308,1977661132,2058593750,2037353515,1884704589,1943481445,2000976562⟩)
        (⟨0,0,0,0,-179687500,84838866,47119140,13427734,-83312989,-291992188,-231445313⟩, ⟨1921875000,1804687500,1835937500,1777343750,1830993652,1947387695,2047119140,2013427734,1852661132,1950134277,2023864745⟩)
        (⟨0,0,0,0,-179687500,67718505,33020019,-4699708,-46829225,-341735840,-287231446⟩, ⟨1945312500,1781250000,1847656250,1765625000,1830490112,1932281494,2033020019,1995300292,1831878662,1968734741,2061264038⟩)
        (⟨0,0,0,0,-157226563,81390380,48889160,18493652,-57479859,-267120362,-213684083⟩, ⟨1937500000,1820312500,1859375000,1800781250,1852462768,1962554931,2048889160,2018493652,1864440917,1962051391,2038284301⟩)
        (⟨0,0,0,0,-157226563,67382812,38085937,2929687,-20141602,-315551759,-267822266⟩, ⟨1960937500,1796875000,1871093750,1789062500,1852050780,1950195312,2038085937,2002929687,1843872070,1980712890,2077270507⟩)
        (⟨0,0,0,0,-134765625,99731444,59814453,55419921,-109130860,-150573731,-93017579⟩, ⟨1906250000,1882812500,1859375000,1847656250,1874572753,1996948242,2059814453,2055419921,1916381835,1936096191,1970886229⟩)
        (⟨0,0,0,0,-134765625,88836669,58166503,36560058,-70327760,-195617676,-143432618⟩, ⟨1929687500,1859375000,1871093750,1835937500,1874252319,1987335205,2058166503,2036560058,1896438598,1955001831,2012130737⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,87463378,54748535,49499511,-86593629,-128509522,-79376221⟩, ⟨1921875000,1898437500,1882812500,1871093750,1895782470,2004333496,2054748535,2049499511,1927749633,1947433471,1980819702⟩)
        (⟨0,0,0,0,-112304688,76049804,51513671,32470703,-48217774,-173767091,-130737305⟩, ⟨1945312500,1875000000,1894531250,1859375000,1895446776,1994262695,2051513671,2032470703,1907775878,1966308593,2021606444⟩)
        (⟨0,0,0,0,-134765625,74829101,48095703,20263671,-32958985,-243347169,-197631836⟩, ⟨1953125000,1835937500,1882812500,1824218750,1873840332,1974975585,2048095703,2020263671,1876037597,1973754882,2051025390⟩)
        (⟨0,0,0,0,-134765625,63934325,40588378,2685546,3067016,-290466309,-251586915⟩, ⟨1976562500,1812500000,1894531250,1812500000,1873519897,1965362548,2040588378,2002685546,1855682373,1992172241,2088760375⟩)
        (⟨0,0,0,0,-112304688,65155029,44738769,18737792,-10025025,-220672608,-183288575⟩, ⟨1968750000,1851562500,1906250000,1847656250,1895126342,1984649658,2044738769,2018737792,1887451171,1985153198,2062088012⟩)
        (⟨0,0,0,0,-112304688,53222656,40527343,-1464844,25634765,-266479493,-238525391⟩, ⟨1992187500,1828125000,1917968750,1835937500,1894775390,1974121093,2040527343,1998535156,1867065429,2003540039,2098510741⟩)
        (⟨0,0,0,0,-179687500,53710937,21484375,-24414063,-12451172,-390380860,-342285157⟩, ⟨1968750000,1757812500,1859375000,1753906250,1830078125,1919921875,2021484375,1975585937,1811279296,1986816406,2097167968⟩)
        (⟨0,0,0,0,-179687500,33477782,12512207,-53955079,19729613,-437927247,-403930665⟩, ⟨1992187500,1734375000,1871093750,1742187500,1829483032,1902069091,2012512207,1946044921,1790313720,2004562377,2127639770⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,54412841,29846191,-21850586,12985228,-362884522,-325500489⟩, ⟨1984375000,1773437500,1882812500,1777343750,1851669311,1938751220,2029846191,1978149414,1823364257,1998641967,2110488891⟩)
        (⟨0,0,0,0,-157226563,30029296,18310546,-47607422,46752929,-409118653,-384887696⟩, ⟨2007812500,1750000000,1894531250,1765625000,1850952147,1917236328,2018310546,1952392578,1802185058,2016662597,2143249511⟩)
        (⟨0,0,0,0,-179687500,5981444,-5859375,-82031250,52551269,-484375001,-464843750⟩, ⟨2015625000,1710937500,1882812500,1730468750,1828674316,1877807617,1994140625,1917968750,1768920898,2022399902,2158752440⟩)
        (⟨0,0,0,0,-179687500,-20477296,-29052735,-116943360,78994750,-532211304,-525024415⟩, ⟨2039062500,1687500000,1894531250,1718750000,1827896118,1854461669,1970947265,1883056640,1747589111,2040328979,2190505981⟩)
        (⟨0,0,0,0,-157226563,6683349,-1342774,-77514649,76065062,-455718995,-443542481⟩, ⟨2031250000,1726562500,1906250000,1753906250,1850265502,1896636962,1998657226,1922485351,1781066894,2034774780,2176651000⟩)
        (⟨0,0,0,0,-157226563,-30151368,-27343750,-115234375,103820800,-511535646,-501464844⟩, ⟨2054687500,1703125000,1917968750,1742187500,1849182128,1864135742,1972656250,1884765625,1760009765,2052124023,2205566405⟩)
        (⟨0,0,0,0,-134765625,45776366,34423828,-20751954,37780761,-336486817,-309448243⟩, ⟨2000000000,1789062500,1906250000,1800781250,1872985839,1949340820,2034423828,1979248046,1834899902,2010375976,2123168944⟩)
        (⟨0,0,0,0,-134765625,25543212,18310546,-46142579,69656371,-382064820,-366577149⟩, ⟨2023437500,1765625000,1917968750,1789062500,1872390747,1931488037,2018310546,1953857421,1813995361,2028671264,2158218383⟩))))))
      (.node (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,36102294,29907226,-22827149,59768676,-311248780,-294128418⟩, ⟨2015625000,1804687500,1929687500,1824218750,1894271850,1959014892,2029907226,1977172851,1846374511,2022018432,2135208129⟩)
        (⟨0,0,0,0,-112304688,9643554,10498046,-51513672,91552734,-363189698,-348999024⟩, ⟨2039062500,1781250000,1941406250,1812500000,1893493651,1935668945,2010498046,1948486328,1825744628,2039978027,2168273925⟩)
        (⟨0,0,0,0,-134765625,-6103517,-4638672,-79345704,99426269,-435943605,-422973633⟩, ⟨2046875000,1742187500,1929687500,1777343750,1871459960,1903564453,1995361328,1920654296,1793151855,2046325683,2189147948⟩)
        (⟨0,0,0,0,-134765625,-38787843,-32470704,-113037110,128921508,-490341187,-479141236⟩, ⟨2070312500,1718750000,1941406250,1765625000,1870498657,1874725341,1967529296,1886962890,1772369384,2063751220,2217102050⟩)
        (⟨0,0,0,0,-112304688,-17852784,-12084961,-80688477,123062133,-415649415,-405761719⟩, ⟨2062500000,1757812500,1953125000,1800781250,1892684936,1911407470,1987915039,1919311523,1805175781,2057739257,2199066162⟩)
        (⟨0,0,0,0,-112304688,-46386719,-36132813,-110351563,151611328,-468627931,-470947266⟩, ⟨2085937500,1734375000,1964843750,1789062500,1891845702,1886230468,1963867187,1889648437,1783813476,2074951171,2227783202⟩)
        (⟨0,0,0,0,-179687500,-62500001,-57617188,-159179688,104736328,-589965821,-584472657⟩, ⟨2062500000,1664062500,1906250000,1707031250,1826660156,1817382812,1942382812,1840820312,1726318359,2057373046,2217529296⟩)
        (⟨0,0,0,0,-179687500,-105560304,-95947266,-201904297,130203246,-648239136,-643188477⟩, ⟨2085937500,1640625000,1917968750,1695312500,1825393676,1779388427,1904052734,1798095703,1705108642,2074127197,2239807128⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,-68023682,-60424805,-153442383,131301879,-567871094,-558654786⟩, ⟨2078125000,1679687500,1929687500,1730468750,1848068236,1830718994,1939575195,1846557617,1739013671,2069213867,2230682373⟩)
        (⟨0,0,0,0,-157226563,-106933594,-94970704,-192138672,158508300,-624725343,-622619629⟩, ⟨2101562500,1656250000,1941406250,1718750000,1846923827,1796386718,1905029296,1807861328,1717864990,2086242675,2255187987⟩)
        (⟨0,0,0,0,-179687500,-237670899,-219726563,-319335938,133056640,-769714356,-787719727⟩, ⟨2109375000,1593750000,1929687500,1671875000,1822570800,1681030273,1780273437,1680664062,1661407470,2086791992,2229736328⟩)
        (⟨0,0,0,0,-134765625,-72509767,-61767579,-147216797,158142089,-545257569,-545227051⟩, ⟨2093750000,1695312500,1953125000,1753906250,1869506835,1844970703,1938232421,1852783203,1751129150,2080993652,2244445800⟩)
        (⟨0,0,0,0,-134765625,-107269288,-92529297,-181884766,181823729,-600692750,-614776612⟩, ⟨2117187500,1671875000,1964843750,1742187500,1868484497,1814300537,1907470703,1818115234,1729156494,2097503662,2267517089⟩)
        (⟨0,0,0,0,-112304688,-75958252,-61645508,-140502930,177703856,-522125245,-537536622⟩, ⟨2109375000,1710937500,1976562500,1777343750,1890975951,1860137939,1938354492,1859497070,1761886596,2091857910,2251800537⟩)
        (⟨0,0,0,0,-112304688,-106567383,-88623047,-176269532,202697753,-579925538,-605529786⟩, ⟨2132812500,1687500000,1988281250,1765625000,1890075683,1833129882,1911376953,1823730468,1739776611,2108581542,2274230956⟩)
        (⟨0,0,0,0,-134765625,-220703125,-198242188,-295410157,178955078,-723266602,-764404297⟩, ⟨2140625000,1625000000,1976562500,1718750000,1866210937,1732421875,1801757812,1704589843,1683227539,2109619140,2248291015⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,-531250000,-605468750,-417968750,-934570313,208984375,238281250⟩, ⟨1562500000,2218750000,1718750000,2046875000,1902343750,1531250000,1394531250,1582031250,2158203125,1614257812,981445312⟩)
        (⟨0,0,0,0,-89843750,-311279297,-375000000,-253417969,-685058594,140136718,172851562⟩, ⟨1656250000,2125000000,1765625000,2000000000,1908813476,1725341796,1625000000,1746582031,2093750000,1705322265,1276367187⟩)
        (⟨0,0,0,0,-89843750,-52947999,-111480713,-38330079,-449234009,170959472,228393554⟩, ⟨1750000000,2101562500,1812500000,1988281250,1913223266,1898651123,1888519287,1961669921,2085784912,1794281005,1555770873⟩)
        (⟨0,0,0,0,-89843750,-28564454,-81542969,-18066407,-394836427,142456054,200927734⟩, ⟨1773437500,2078125000,1824218750,1976562500,1913940429,1920166015,1918457031,1981933593,2068481445,1815856933,1618225097⟩)
        (⟨0,0,0,0,-67382813,-67810059,-124755860,-39062500,-432067872,191406250,237304687⟩, ⟨1765625000,2117187500,1835937500,2011718750,1934356688,1903747558,1875244140,1960937500,2096801757,1804931640,1560852050⟩)
        (⟨0,0,0,0,-67382813,-40573121,-92071534,-22583008,-378356934,161590575,208190917⟩, ⟨1789062500,2093750000,1847656250,2000000000,1935157775,1927780151,1907928466,1977416992,2079284667,1826339721,1621856688⟩)
        (⟨0,0,0,0,-89843750,-5218507,-56396485,732421,-343795777,112854003,170288085⟩, ⟨1796875000,2054687500,1835937500,1964843750,1914627075,1940765380,1943603515,2000732421,2050994873,1837226867,1679244994⟩)
        (⟨0,0,0,0,-89843750,17089843,-31738282,18066406,-293273927,80200195,136474609⟩, ⟨1820312500,2031250000,1847656250,1953125000,1915283203,1960449218,1968261718,2018066406,2033081054,1857788085,1734741210⟩))
      (BinTree.of8
        (⟨0,0,0,0,-67382813,-19042969,-64086915,-7568360,-325836183,130676269,177368164⟩, ⟨1812500000,2070312500,1859375000,1988281250,1935791015,1946777343,1935913085,1992431640,2061584472,1847564697,1681427001⟩)
        (⟨0,0,0,0,-67382813,-885010,-40161133,5981445,-274780274,98663329,144836425⟩, ⟨1835937500,2046875000,1871093750,1976562500,1936325072,1962799072,1959838867,2005981445,2043701171,1868606567,1739562987⟩)
        (⟨0,0,0,0,-44921875,-132812500,-174804688,-86914063,-414306641,165527343,200195312⟩, ⟨1781250000,2109375000,1859375000,2023437500,1955078125,1882812500,1825195312,1913085937,2088378906,1815673828,1561767578⟩)
        (⟨0,0,0,0,-44921875,-40390016,-82336426,-17059327,-309341431,149108886,184692382⟩, ⟨1828125000,2085937500,1882812500,2011718750,1956733703,1946151733,1917663574,1982940673,2072357177,1858062744,1685043334⟩)
        (⟨0,0,0,0,-44921875,-20935060,-55541993,-4638672,-258941651,116271972,150512695⟩, ⟨1851562500,2062500000,1894531250,2000000000,1957305908,1963317871,1944458007,1995361328,2054260253,1878936767,1741729736⟩)
        (⟨0,0,0,0,-22460938,-71594239,-102905274,-37719727,-293212892,164855957,193725585⟩, ⟨1843750000,2101562500,1906250000,2035156250,1977386474,1936828613,1897094726,1962280273,2083312988,1868377685,1686065673⟩)
        (⟨0,0,0,0,-22460938,-50582886,-77514649,-23559571,-242492676,132232665,157897949⟩, ⟨1867187500,2078125000,1917968750,2023437500,1978004455,1955368041,1922485351,1976440429,2065002441,1889297485,1743347167⟩)
        (⟨0,0,0,0,-89843750,38360595,-7568360,33447265,-243591309,46401977,100616455⟩, ⟨1843750000,2007812500,1859375000,1941406250,1915908813,1979217529,1992431640,2033447265,2014816284,1878204345,1787414550⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,52368163,10253906,38818359,-199096681,10314941,61889648⟩, ⟨1867187500,1984375000,1871093750,1929687500,1916320800,1991577148,2010253906,2038818359,1996154785,1898681640,1840698242⟩)
        (⟨0,0,0,0,-67382813,16235351,-20019532,18066406,-226196290,65368652,109130859⟩, ⟨1859375000,2023437500,1882812500,1964843750,1936828612,1977905273,1979980468,2018066406,2025634765,1889282226,1795532226⟩)
        (⟨0,0,0,0,-67382813,32318115,-610352,28686523,-178619385,29556273,70953369⟩, ⟨1882812500,2000000000,1894531250,1953125000,1937301635,1992095947,1999389648,2028686523,2007064819,1909484863,1846588134⟩)
        (⟨0,0,0,0,-89843750,60150145,25085449,42297363,-153503418,-27420045,20843505⟩, ⟨1890625000,1960937500,1882812500,1917968750,1916549682,1998443603,2025085449,2042297363,1977401733,1918792724,1891662597⟩)
        (⟨0,0,0,0,-89843750,71044921,39550781,45898437,-108032228,-65795899,-20996094⟩, ⟨1914062500,1937500000,1894531250,1906250000,1916870117,2008056640,2039550781,2045898437,1958496093,1938842773,1942016601⟩)
        (⟨0,0,0,0,-67382813,41137695,14404296,30517578,-134338380,-8178711,30029296⟩, ⟨1906250000,1976562500,1906250000,1941406250,1937561034,1999877929,2014404296,2030517578,1988220214,1929626464,1897644042⟩)
        (⟨0,0,0,0,-67382813,48919677,26306152,33264160,-89141846,-47286988,-12542725⟩, ⟨1929687500,1953125000,1917968750,1929687500,1937789916,2006744384,2026306152,2033264160,1969192504,1949661254,1947738646⟩)
        (⟨0,0,0,0,-44921875,-4852296,-34088135,3662109,-209732056,81848144,114624023⟩, ⟨1875000000,2039062500,1906250000,1988281250,1957778930,1977508544,1965911865,2003662109,2035980224,1899627685,1796981811⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,7080077,-16357422,10498046,-161956788,46325683,77026367⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958129882,1988037109,1983642578,2010498046,2017517089,1920135498,1850799560⟩)
        (⟨0,0,0,0,-22460938,-33203125,-55419922,-12939454,-193908692,98022460,120361328⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978515624,1970703125,1944580078,1987060546,2046508789,1909973144,1798645019⟩)
        (⟨0,0,0,0,-22460938,-19454957,-36621094,-7049561,-146820069,62225341,81115722⟩, ⟨1914062500,2031250000,1941406250,2000000000,1978919982,1982833862,1963378906,1992950439,2027832031,1930313110,1851501464⟩)
        (⟨0,0,0,0,-44921875,-18676758,-29785157,-18310547,-116821290,-33020020,-10620118⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958435058,1983520507,1970214843,1981689453,1979187011,1940185546,1898071289⟩)
        (⟨0,0,0,0,-89843750,71044921,45898437,39550781,-65795899,-108032228,-68115235⟩, ⟨1937500000,1914062500,1906250000,1894531250,1916870117,2008056640,2045898437,2039550781,1938842773,1958496093,1988525390⟩)
        (⟨0,0,0,0,-89843750,60150145,42297363,25085449,-27420045,-153503418,-119750977⟩, ⟨1960937500,1890625000,1917968750,1882812500,1916549682,1998443603,2042297363,2025085449,1918792724,1977401733,2029403686⟩)
        (⟨0,0,0,0,-67382813,48919677,33264160,26306152,-47286988,-89141846,-59509278⟩, ⟨1953125000,1929687500,1929687500,1917968750,1937789916,2006744384,2033264160,2026306152,1949661254,1969192504,1993545532⟩)
        (⟨0,0,0,0,-67382813,41137695,30517578,14404296,-8178711,-134338380,-110473633⟩, ⟨1976562500,1906250000,1941406250,1906250000,1937561034,1999877929,2030517578,2014404296,1929626464,1988220214,2035461425⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,52368163,38818359,10253906,10314941,-199096681,-172119141⟩, ⟨1984375000,1867187500,1929687500,1871093750,1916320800,1991577148,2038818359,2010253906,1898681640,1996154785,2069274901⟩)
        (⟨0,0,0,0,-89843750,38360595,33447265,-7568360,46401977,-243591309,-226196290⟩, ⟨2007812500,1843750000,1941406250,1859375000,1915908813,1979217529,2033447265,1992431640,1878204345,2014816284,2107620239⟩)
        (⟨0,0,0,0,-67382813,32318115,28686523,-610352,29556273,-178619385,-162780762⟩, ⟨2000000000,1882812500,1953125000,1894531250,1937301635,1992095947,2028686523,1999389648,1909484863,2007064819,2075454711⟩)
        (⟨0,0,0,0,-67382813,16235351,18066406,-20019532,65368652,-226196290,-214599610⟩, ⟨2023437500,1859375000,1964843750,1882812500,1936828612,1977905273,2018066406,1979980468,1889282226,2025634765,2113159179⟩)
        (⟨0,0,0,0,-44921875,-18676758,-18310547,-29785157,-33020020,-116821290,-104248047⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958435058,1983520507,1981689453,1970214843,1940185546,1979187011,1989562988⟩)
        (⟨0,0,0,0,-44921875,7080077,10498046,-16357422,46325683,-161956788,-155578614⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958129882,1988037109,2010498046,1983642578,1920135498,2017517089,2078308104⟩)
        (⟨0,0,0,0,-44921875,-4852296,3662109,-34088135,81848144,-209732056,-210479737⟩, ⟨2039062500,1875000000,1988281250,1906250000,1957778930,1977508544,2003662109,1965911865,1899627685,2035980224,2115295410⟩)
        (⟨0,0,0,0,-22460938,-19454957,-7049561,-36621094,62225341,-146820069,-151611329⟩, ⟨2031250000,1914062500,2000000000,1941406250,1978919982,1982833862,1992950439,1963378906,1930313110,2027832031,2079620361⟩))
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-33203125,-12939454,-55419922,98022460,-193908692,-205932618⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978515624,1970703125,1987060546,1944580078,1909973144,2046508789,2118286132⟩)
        (⟨0,0,0,0,-89843750,17089843,18066406,-31738282,80200195,-293273927,-279541016⟩, ⟨2031250000,1820312500,1953125000,1847656250,1915283203,1960449218,2018066406,1968261718,1857788085,2033081054,2142944335⟩)
        (⟨0,0,0,0,-89843750,-5218507,732421,-56396485,112854003,-343795777,-337554932⟩, ⟨2054687500,1796875000,1964843750,1835937500,1914627075,1940765380,2000732421,1943603515,1837226867,2050994873,2176574707⟩)
        (⟨0,0,0,0,-67382813,-885010,5981445,-40161133,98663329,-274780274,-272460938⟩, ⟨2046875000,1835937500,1976562500,1871093750,1936325072,1962799072,2005981445,1959838867,1868606567,2043701171,2147613525⟩)
        (⟨0,0,0,0,-67382813,-19042969,-7568360,-64086915,130676269,-325836183,-331726075⟩, ⟨2070312500,1812500000,1988281250,1859375000,1935791015,1946777343,1992431640,1935913085,1847564697,2061584472,2179748534⟩)
        (⟨0,0,0,0,-89843750,-28564454,-18066407,-81542969,142456054,-394836427,-399780274⟩, ⟨2078125000,1773437500,1976562500,1824218750,1913940429,1920166015,1981933593,1918457031,1815856933,2068481445,2205444335⟩)
        (⟨0,0,0,0,-89843750,-52947999,-38330079,-111480713,170959472,-449234009,-463409424⟩, ⟨2101562500,1750000000,1988281250,1812500000,1913223266,1898651123,1961669921,1888519287,1794281005,2085784912,2232727050⟩)
        (⟨0,0,0,0,-67382813,-40573121,-22583008,-92071534,161590575,-378356934,-392395020⟩, ⟨2093750000,1789062500,2000000000,1847656250,1935157775,1927780151,1977416992,1907928466,1826339721,2079284667,2210296630⟩)))))
      (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-67382813,-67810059,-39062500,-124755860,191406250,-432067872,-454467774⟩, ⟨2117187500,1765625000,2011718750,1835937500,1934356688,1903747558,1960937500,1875244140,1804931640,2096801757,2239257812⟩)
        (⟨0,0,0,0,-44921875,-20935060,-4638672,-55541993,116271972,-258941651,-266784668⟩, ⟨2062500000,1851562500,2000000000,1894531250,1957305908,1963317871,1995361328,1944458007,1878936767,2054260253,2150695800⟩)
        (⟨0,0,0,0,-44921875,-40390016,-17059327,-82336426,149108886,-309341431,-324493409⟩, ⟨2085937500,1828125000,2011718750,1882812500,1956733703,1946151733,1982940673,1917663574,1858062744,2072357177,2184509277⟩)
        (⟨0,0,0,0,-22460938,-50582886,-23559571,-77514649,132232665,-242492676,-262451172⟩, ⟨2078125000,1867187500,2023437500,1917968750,1978004455,1955368041,1976440429,1922485351,1889297485,2065002441,2155364990⟩)
        (⟨0,0,0,0,-22460938,-71594239,-37719727,-102905274,164855957,-293212892,-320983887⟩, ⟨2101562500,1843750000,2035156250,1906250000,1977386474,1936828613,1962280273,1897094726,1868377685,2083312988,2190856933⟩)
        (⟨0,0,0,0,-44921875,-132812500,-86914063,-174804688,165527343,-414306641,-448730469⟩, ⟨2109375000,1781250000,2023437500,1859375000,1955078125,1882812500,1913085937,1825195312,1815673828,2088378906,2197753906⟩)
        (⟨0,0,0,0,-89843750,-311279297,-253417969,-375000000,140136718,-685058594,-738281250⟩, ⟨2125000000,1656250000,2000000000,1765625000,1908813476,1725341796,1746582031,1625000000,1705322265,2093750000,2172363281⟩)
        (⟨0,0,0,0,-89843750,-531250000,-417968750,-605468750,208984375,-934570313,-1044921875⟩, ⟨2218750000,1562500000,2046875000,1718750000,1902343750,1531250000,1582031250,1394531250,1614257812,2158203125,2240234375⟩))
      (BinTree.of8
        (⟨0,0,0,0,0,-675781250,-691406250,-550781250,-916015625,291992187,267578125⟩, ⟨1625000000,2281250000,1812500000,2140625000,1984375000,1476562500,1308593750,1449218750,2200195312,1650390625,943359375⟩)
        (⟨0,0,0,0,0,-455810547,-479980469,-367187500,-648925782,205566406,199218750⟩, ⟨1718750000,2187500000,1859375000,2093750000,1990844726,1670654296,1520019531,1632812500,2135009765,1742187500,1242675781⟩)
        (⟨0,0,0,0,0,-310546875,-324218750,-242187500,-413085938,100097656,92773437⟩, ⟨1812500000,2093750000,1906250000,2046875000,1995117187,1798828125,1675781250,1757812500,2066894531,1831054687,1516601562⟩)
        (⟨0,0,0,0,0,-113769532,-120117188,-82031250,-187255860,67016601,70068359⟩, ⟨1906250000,2046875000,1953125000,2023437500,1998779296,1936035156,1879882812,1917968750,2036254882,1918701171,1784423828⟩)
        (⟨0,0,0,0,0,-90942383,-84716797,-72753907,-91613770,-7446290,-10498047⟩, ⟨1953125000,2000000000,1976562500,2000000000,1999450683,1956176757,1915283203,1927246093,1998779296,1959655761,1891906738⟩)
        (⟨0,0,0,0,44921875,-217163086,-202148438,-166992188,-172058106,81787109,53222656⟩, ⟨1937500000,2078125000,2000000000,2070312500,2038879394,1881225585,1797851562,1833007812,2053833007,1936462402,1764221191⟩)
        (⟨0,0,0,0,44921875,-194335938,-167968750,-156250000,-77880860,6103515,-26855469⟩, ⟨1984375000,2031250000,2023437500,2046875000,2039550781,1901367187,1832031250,1843750000,2016357421,1977294921,1870361328⟩)
        (⟨0,0,0,0,0,-90942383,-72753907,-84716797,-7446290,-91613770,-104370118⟩, ⟨2000000000,1953125000,2000000000,1976562500,1999450683,1956176757,1927246093,1915283203,1959655761,1998779296,1984008789⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,0,-113769532,-82031250,-120117188,67016601,-187255860,-214355469⟩, ⟨2046875000,1906250000,2023437500,1953125000,1998779296,1936035156,1917968750,1879882812,1918701171,2036254882,2062866210⟩)
        (⟨0,0,0,0,44921875,-194335938,-156250000,-167968750,6103515,-77880860,-120605469⟩, ⟨2031250000,1984375000,2046875000,2023437500,2039550781,1901367187,1843750000,1832031250,1977294921,2016357421,1962158203⟩)
        (⟨0,0,0,0,44921875,-217163086,-166992188,-202148438,81787109,-172058106,-228881836⟩, ⟨2078125000,1937500000,2070312500,2000000000,2038879394,1881225585,1833007812,1797851562,1936462402,2053833007,2040771484⟩)
        (⟨0,0,0,0,0,-310546875,-242187500,-324218750,100097656,-413085938,-482421875⟩, ⟨2093750000,1812500000,2046875000,1906250000,1995117187,1798828125,1757812500,1675781250,1831054687,2066894531,2079589843⟩)
        (⟨0,0,0,0,0,-455810547,-367187500,-479980469,205566406,-648925782,-764648438⟩, ⟨2187500000,1718750000,2093750000,1859375000,1990844726,1670654296,1632812500,1520019531,1742187500,2135009765,2182617187⟩)
        (⟨0,0,0,0,0,-675781250,-550781250,-691406250,291992187,-916015625,-1074218750⟩, ⟨2281250000,1625000000,2140625000,1812500000,1984375000,1476562500,1449218750,1308593750,1650390625,2200195312,2254882812⟩)
        (⟨0,0,0,0,89843750,-753906250,-746093750,-589843750,-649414063,217285156,135742187⟩, ⟨1781250000,2250000000,1953125000,2187500000,2068359375,1480468750,1253906250,1410156250,2167480468,1772460937,1163085937⟩)
        (⟨0,0,0,0,89843750,-579589844,-542968750,-472656250,-403076172,108398437,25390625⟩, ⟨1875000000,2156250000,2000000000,2140625000,2073486328,1634277343,1457031250,1527343750,2098144531,1863037109,1447509765⟩))
      (BinTree.of8
        (⟨0,0,0,0,89843750,-488281250,-429687500,-406250000,-194335938,-26367188,-107421875⟩, ⟨1968750000,2062500000,2046875000,2093750000,2076171875,1714843750,1570312500,1593750000,2026367187,1948242187,1688476562⟩)
        (⟨0,0,0,0,89843750,-488281250,-406250000,-429687500,-26367188,-194335938,-294921875⟩, ⟨2062500000,1968750000,2093750000,2046875000,2076171875,1714843750,1593750000,1570312500,1948242187,2026367187,1872070312⟩)
        (⟨0,0,0,0,89843750,-579589844,-472656250,-542968750,108398437,-403076172,-540527344⟩, ⟨2156250000,1875000000,2140625000,2000000000,2073486328,1634277343,1527343750,1457031250,1863037109,2098144531,2002929687⟩)
        (⟨0,0,0,0,89843750,-753906250,-589843750,-746093750,217285156,-649414063,-830078125⟩, ⟨2250000000,1781250000,2187500000,1953125000,2068359375,1480468750,1410156250,1253906250,1772460937,2167480468,2112792968⟩)
        (⟨0,0,0,0,179687500,-1072753907,-1001953125,-884765625,-663818360,204589843,20507812⟩, ⟨1843750000,2312500000,2046875000,2281250000,2145263671,1271972656,998046875,1115234375,2192382812,1800537109,1058837890⟩)
        (⟨0,0,0,0,179687500,-931640625,-855468750,-761718750,-427734375,73242187,-80078125⟩, ⟨1937500000,2218750000,2093750000,2234375000,2149414062,1396484375,1144531250,1238281250,2124023437,1889648437,1336914062⟩)
        (⟨0,0,0,0,179687500,-807128907,-694335938,-688476563,-213623047,-43457032,-202148438⟩, ⟨2031250000,2125000000,2140625000,2187500000,2153076171,1506347656,1305664062,1311523437,2053955078,1975830078,1584228515⟩)
        (⟨0,0,0,0,179687500,-807128907,-688476563,-694335938,-43457032,-213623047,-388183594⟩, ⟨2125000000,2031250000,2187500000,2140625000,2153076171,1506347656,1311523437,1305664062,1975830078,2053955078,1769287109⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,179687500,-931640625,-761718750,-855468750,73242187,-427734375,-644531250⟩, ⟨2218750000,1937500000,2234375000,2093750000,2149414062,1396484375,1238281250,1144531250,1889648437,2124023437,1885742187⟩)
        (⟨0,0,0,0,179687500,-1072753907,-884765625,-1001953125,204589843,-663818360,-927246094⟩, ⟨2312500000,1843750000,2281250000,2046875000,2145263671,1271972656,1115234375,998046875,1800537109,2192382812,1986816406⟩)
        (⟨0,0,0,0,269531250,-1175781250,-1039062500,-1023437500,-255859375,-91796875,-339843750⟩, ⟨2093750000,2187500000,2234375000,2281250000,2228515625,1253906250,960937500,976562500,2076171875,2000000000,1445312500⟩)
        (⟨0,0,0,0,269531250,-1175781250,-1023437500,-1039062500,-91796875,-255859375,-523437500⟩, ⟨2187500000,2093750000,2281250000,2234375000,2228515625,1253906250,976562500,960937500,2000000000,2076171875,1619140625⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8)
      lrZ16))))

private theorem check_hull_0 : allPow2 8 0 (fun i => !(0 < killRound i) || boxInHull (boxAt i) hull_0) = true := by decide

private theorem check_lr_0_0 : allPow2 5 0 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true := by decide

private theorem check_lr_0_1 : allPow2 5 32 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true := by decide

private theorem check_lr_0_2 : allPow2 5 64 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true := by decide

private theorem check_lr_0_3 : allPow2 5 96 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true := by decide

private theorem check_lr_0_4 : allPow2 5 128 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true := by decide

private theorem check_lr_0_5 : allPow2 5 160 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true := by decide

private theorem check_lr_0_6 : allPow2 5 192 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true := by decide

private theorem check_lr_0_7 : allPow2 5 224 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true := by decide

private theorem check_lr_0 : allPow2 8 0 (fun i => !(0 < killRound i) || btGet lrZ lrTbl_0 8 i == computeLR (boxAt i) hull_0) = true :=
  allPow2_8_of_5 check_lr_0_0 check_lr_0_1 check_lr_0_2 check_lr_0_3 check_lr_0_4 check_lr_0_5 check_lr_0_6 check_lr_0_7

private theorem check_kills_0_0 : allPow2 6 0 (fun i => !(killRound i == 1) || checkKilledAt 0 hull_0 lrTbl_0 i) = true := by decide

private theorem check_kills_0_1 : allPow2 6 64 (fun i => !(killRound i == 1) || checkKilledAt 0 hull_0 lrTbl_0 i) = true := by decide

private theorem check_kills_0_2 : allPow2 6 128 (fun i => !(killRound i == 1) || checkKilledAt 0 hull_0 lrTbl_0 i) = true := by decide

private theorem check_kills_0_3 : allPow2 6 192 (fun i => !(killRound i == 1) || checkKilledAt 0 hull_0 lrTbl_0 i) = true := by decide

private theorem check_kills_0 : allPow2 8 0 (fun i => !(killRound i == 1) || checkKilledAt 0 hull_0 lrTbl_0 i) = true :=
  allPow2_8_of_6 check_kills_0_0 check_kills_0_1 check_kills_0_2 check_kills_0_3

def hull_1 : List Pt32 := [(-28, -8), (-20, -20), (-16, -20), (-4, -14), (4, -8), (4, 8), (-4, 14), (-16, 20), (-20, 20), (-28, 8)]

def lrTbl_1 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-314453125,325683593,194824218,246582031,-451171875,-135864258,49072265⟩, ⟨1687500000,1828125000,1625000000,1695312500,1709716796,2068847656,2194824218,2246582031,1897583007,1776123046,1770996093⟩)
        (⟨0,0,0,0,-314453125,353698730,230957031,262965220,-332000733,-223342896,-53833008⟩, ⟨1734375000,1781250000,1648437500,1671875000,1710540771,2093566894,2230957031,2263183593,1857299804,1816955566,1882690429⟩)
        (⟨0,0,0,0,-314453125,353698730,262965220,230957031,-223342896,-332000733,-156982422⟩, ⟨1781250000,1734375000,1671875000,1648437500,1710540771,2093566894,2263183593,2230957031,1816955566,1857299804,1984313964⟩)
        (⟨0,0,0,0,-314453125,325683593,246582031,194824218,-135864258,-451171875,-276367188⟩, ⟨1828125000,1687500000,1695312500,1625000000,1709716796,2068847656,2246582031,2194824218,1776123046,1897583007,2085571289⟩)
        (⟨0,0,0,0,-224609375,-17028809,-152954102,2563476,-698120118,163940429,282653808⟩, ⟨1609375000,2031250000,1648437500,1859375000,1785919189,1839294433,1847045898,2002563476,2045867919,1682769775,1364105224⟩)
        (⟨0,0,0,0,-247070313,170410156,19897460,161743164,-611389161,121887207,272827148⟩, ⟨1640625000,1992187500,1648437500,1824218750,1768798827,1968261718,2019897460,2161743164,2022583007,1717559814,1503875732⟩)
        (⟨0,0,0,0,-247070313,214508056,67657470,196990966,-554939271,84822656,233459472⟩, ⟨1664062500,1968750000,1660156250,1812500000,1770095824,2007171630,2067657470,2196990966,2003890991,1740180969,1574760436⟩)
        (⟨0,0,0,0,-269531250,288772582,142303466,233581542,-522285462,30135156,190826416⟩, ⟨1671875000,1929687500,1648437500,1777343750,1750709533,2054489135,2142303466,2233581542,1974975585,1752189636,1641716002⟩))
      (BinTree.of8
        (⟨0,0,0,0,-269531250,302001952,177490234,238525390,-463928224,-11857031,149376922⟩, ⟨1695312500,1906250000,1660156250,1765625000,1751098632,2066162109,2177490234,2238525390,1956359863,1774536132,1710449218⟩)
        (⟨0,0,0,0,-247070313,256530761,113769531,216430664,-498260499,42830469,194030761⟩, ⟨1687500000,1945312500,1671875000,1800781250,1771331786,2044250488,2113769531,2216430664,1985198974,1762725830,1645111083⟩)
        (⟨0,0,0,0,-247070313,277023315,157089233,220581054,-441352845,2261341,151350991⟩, ⟨1710937500,1921875000,1683593750,1789062500,1771934508,2062332153,2157089233,2220581054,1966506958,1784889221,1713325499⟩)
        (⟨0,0,0,0,-224609375,135314940,-2349854,130523681,-584693909,135848998,277374267⟩, ⟨1656250000,2007812500,1671875000,1847656250,1789337158,1955505371,1997650146,2130523681,2032451629,1728431701,1511131286⟩)
        (⟨0,0,0,0,-224609375,176818847,43457031,163574218,-529693605,98405571,237365722⟩, ⟨1679687500,1984375000,1683593750,1835937500,1790557861,1992126464,2043457031,2163574218,2014190673,1750823974,1580108642⟩)
        (⟨0,0,0,0,-202148438,102294921,-25878907,101562500,-558227540,150024414,277587890⟩, ⟨1671875000,2023437500,1695312500,1871093750,1809936522,1944580078,1974121093,2101562500,2042236328,1739379882,1518920898⟩)
        (⟨0,0,0,0,-202148438,141204833,20721435,132415771,-504676819,113342284,241333007⟩, ⟨1695312500,2000000000,1707031250,1859375000,1811080932,1978912353,2020721435,2132415771,2024158477,1761543273,1585990905⟩)
        (⟨0,0,0,0,-224609375,216247558,86883544,192306518,-474464417,58733702,197296142⟩, ⟨1703125000,1960937500,1695312500,1824218750,1791717529,2026916503,2086883544,2192306518,1995422363,1773139953,1648551940⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-224609375,248931884,128662109,202270507,-419006349,18704862,156550506⟩, ⟨1726562500,1937500000,1707031250,1812500000,1792678833,2055755615,2128662109,2202270507,1976654052,1795288085,1716461181⟩)
        (⟨0,0,0,0,-202148438,178039550,61645507,161010742,-450897218,74820251,200622558⟩, ⟨1718750000,1976562500,1718750000,1847656250,1812164306,2011413574,2061645507,2161010742,2005645751,1783630371,1652526855⟩)
        (⟨0,0,0,0,-202148438,212799072,100738525,181716918,-396888733,34791410,159851074⟩, ⟨1742187500,1953125000,1730468750,1835937500,1813186645,2042083740,2100738525,2181716918,1986801147,1805641174,1718528747⟩)
        (⟨0,0,0,0,-269531250,275207519,163330078,209716796,-406402588,-98876954,55626922⟩, ⟨1718750000,1859375000,1671875000,1742187500,1751373291,2060729980,2163330078,2209716796,1918212890,1796356201,1772918701⟩)
        (⟨0,0,0,0,-269531250,295295410,195800781,210805409,-292358399,-185852051,-39550782⟩, ⟨1765625000,1812500000,1695312500,1718750000,1752075195,2081787109,2195800781,2222167968,1878417968,1838256835,1891723632⟩)
        (⟨0,0,0,0,-224609375,260086059,158264160,205505371,-363319397,-21680951,111903869⟩, ⟨1750000000,1914062500,1718750000,1800781250,1793006896,2065597534,2158264160,2205505371,1957885742,1817161560,1781394957⟩)
        (⟨0,0,0,0,-224609375,269165038,171752929,209106445,-308227540,-63568116,66762041⟩, ⟨1773437500,1890625000,1730468750,1789062500,1793273925,2073608398,2171752929,2209106445,1939117431,1838989257,1846008300⟩)
        (⟨0,0,0,0,-202148438,233032226,138183593,185791015,-342651368,-5594402,116608192⟩, ⟨1765625000,1929687500,1742187500,1824218750,1813781737,2059936523,2138183593,2185791015,1967956542,1827392578,1783081054⟩))
      (BinTree.of8
        (⟨0,0,0,0,-202148438,241073608,152954101,188354492,-288352967,-46676637,71466364⟩, ⟨1789062500,1906250000,1753906250,1812500000,1814018249,2067031860,2152954101,2188354492,1949111938,1849006652,1845924376⟩)
        (⟨0,0,0,0,-224609375,278762816,185852050,207941385,-253944397,-106933595,21125021⟩, ⟨1796875000,1867187500,1742187500,1777343750,1793556213,2082077026,2185852050,2213073730,1919265747,1859344482,1901870727⟩)
        (⟨0,0,0,0,-224609375,280132445,197492205,203351580,-199310304,-150222779,-27465821⟩, ⟨1820312500,1843750000,1753906250,1765625000,1793853759,2091003417,2200561523,2215576171,1899291992,1879302978,1951019287⟩)
        (⟨0,0,0,0,-202148438,268024444,180191040,205239804,-235132218,-68321229,49266844⟩, ⟨1812500000,1894531250,1765625000,1806640625,1814279555,2081707000,2180191040,2208114623,1939586639,1869819641,1905940055⟩)
        (⟨0,0,0,0,-202148438,269985503,186859130,203050699,-208587647,-89927674,26262637⟩, ⟨1824218750,1882812500,1771484375,1800781250,1814407348,2085540770,2186859130,2209625244,1929588317,1879753112,1930564879⟩)
        (⟨0,0,0,0,-190917969,253265380,170104980,195270839,-225967408,-60028077,51433308⟩, ⟨1820312500,1902343750,1777343750,1818359375,1824630736,2077789306,2170104980,2197082519,1944702147,1875015258,1906501770⟩)
        (⟨0,0,0,0,-190917969,255823059,176544188,193081734,-199743272,-81615449,28429101⟩, ⟨1832031250,1890625000,1783203125,1812500000,1824750899,2081394195,2176544188,2198333740,1934715270,1884937285,1931632994⟩)
        (⟨0,0,0,0,-202148438,252476806,178189061,184048436,-181999207,-133106233,-22247315⟩, ⟨1835937500,1859375000,1777343750,1789062500,1814537047,2082595825,2179931640,2194030761,1909637451,1889694213,1953369140⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-269531250,295295410,210805409,195800781,-185852051,-292358399,-141357422⟩, ⟨1812500000,1765625000,1718750000,1695312500,1752075195,2081787109,2222167968,2195800781,1838256835,1878417968,1991943359⟩)
        (⟨0,0,0,0,-269531250,275207519,209716796,163330078,-98876954,-406402588,-266418458⟩, ⟨1859375000,1718750000,1742187500,1671875000,1751373291,2060729980,2209716796,2163330078,1796356201,1918212890,2091796875⟩)
        (⟨0,0,0,0,-224609375,280132445,203351580,197492205,-150222779,-199310304,-77697754⟩, ⟨1843750000,1820312500,1765625000,1753906250,1793853759,2091003417,2215576171,2200561523,1879302978,1899291992,2000427245⟩)
        (⟨0,0,0,0,-224609375,278762816,207941385,185852050,-106933595,-253944397,-128242493⟩, ⟨1867187500,1796875000,1777343750,1742187500,1793556213,2082077026,2213073730,2185852050,1859344482,1919265747,2049743652⟩)
        (⟨0,0,0,0,-202148438,252476806,184048436,178189061,-133106233,-181999207,-72143555⟩, ⟨1859375000,1835937500,1789062500,1777343750,1814537047,2082595825,2194030761,2179931640,1889694213,1909637451,2002426147⟩)
        (⟨0,0,0,0,-202148438,269985503,203050699,186859130,-89927674,-208587647,-96817017⟩, ⟨1882812500,1824218750,1800781250,1771484375,1814407348,2085540770,2209625244,2186859130,1879753112,1929588317,2053031921⟩)
        (⟨0,0,0,0,-202148438,268024444,205239804,180191040,-68321229,-235132218,-123292923⟩, ⟨1894531250,1812500000,1806640625,1765625000,1814279555,2081707000,2208114623,2180191040,1869819641,1939586639,2077796936⟩)
        (⟨0,0,0,0,-190917969,255823059,193081734,176544188,-81615449,-199743272,-94161988⟩, ⟨1890625000,1832031250,1812500000,1783203125,1824750899,2081394195,2198333740,2176544188,1884937285,1934715270,2053661345⟩))
      (BinTree.of8
        (⟨0,0,0,0,-190917969,253265380,195270839,170104980,-60028077,-225967408,-121017457⟩, ⟨1902343750,1820312500,1818359375,1777343750,1824630736,2077789306,2197082519,2170104980,1875015258,1944702147,2078338622⟩)
        (⟨0,0,0,0,-224609375,269165038,209106445,171752929,-63568116,-308227540,-187866211⟩, ⟨1890625000,1773437500,1789062500,1730468750,1793273925,2073608398,2209106445,2171752929,1838989257,1939117431,2099578856⟩)
        (⟨0,0,0,0,-224609375,260086059,205505371,158264160,-21680951,-363319397,-253799439⟩, ⟨1914062500,1750000000,1800781250,1718750000,1793006896,2065597534,2205505371,2158264160,1817161560,1957885742,2140029907⟩)
        (⟨0,0,0,0,-202148438,241073608,188354492,152954101,-46676637,-288352967,-184188843⟩, ⟨1906250000,1789062500,1812500000,1753906250,1814018249,2067031860,2188354492,2152954101,1849006652,1949111938,2099182128⟩)
        (⟨0,0,0,0,-202148438,233032226,185791015,138183593,-5594402,-342651368,-248291016⟩, ⟨1929687500,1765625000,1824218750,1742187500,1813781737,2059936523,2185791015,2138183593,1827392578,1967956542,2139343261⟩)
        (⟨0,0,0,0,-269531250,302001952,238525390,177490234,-11857031,-463928224,-333984375⟩, ⟨1906250000,1695312500,1765625000,1660156250,1751098632,2066162109,2238525390,2177490234,1774536132,1956359863,2179748534⟩)
        (⟨0,0,0,0,-269531250,288772582,233581542,142303466,30135156,-522285462,-404617310⟩, ⟨1929687500,1671875000,1777343750,1648437500,1750709533,2054489135,2233581542,2142303466,1752189636,1974975585,2217971801⟩)
        (⟨0,0,0,0,-247070313,277023315,220581054,157089233,2261341,-441352845,-327072144⟩, ⟨1921875000,1710937500,1789062500,1683593750,1771934508,2062332153,2220581054,2157089233,1784889221,1966506958,2179626464⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-247070313,256530761,216430664,113769531,42830469,-498260499,-397521973⟩, ⟨1945312500,1687500000,1800781250,1671875000,1771331786,2044250488,2216430664,2113769531,1762725830,1985198974,2218475341⟩)
        (⟨0,0,0,0,-247070313,214508056,196990966,67657470,84822656,-554939271,-469192505⟩, ⟨1968750000,1664062500,1812500000,1660156250,1770095824,2007171630,2196990966,2067657470,1740180969,2003890991,2257293701⟩)
        (⟨0,0,0,0,-247070313,170410156,161743164,19897460,121887207,-611389161,-541320801⟩, ⟨1992187500,1640625000,1824218750,1648437500,1768798827,1968261718,2161743164,2019897460,1717559814,2022583007,2296081542⟩)
        (⟨0,0,0,0,-224609375,248931884,202270507,128662109,18704862,-419006349,-320739747⟩, ⟨1937500000,1726562500,1812500000,1707031250,1792678833,2055755615,2202270507,2128662109,1795288085,1976654052,2179534911⟩)
        (⟨0,0,0,0,-224609375,216247558,192306518,86883544,58733702,-474464417,-389968873⟩, ⟨1960937500,1703125000,1824218750,1695312500,1791717529,2026916503,2192306518,2086883544,1773139953,1995422363,2219009399⟩)
        (⟨0,0,0,0,-202148438,212799072,181716918,100738525,34791410,-396888733,-314712525⟩, ⟨1953125000,1742187500,1835937500,1730468750,1813186645,2042083740,2181716918,2100738525,1805641174,1986801147,2179473876⟩)
        (⟨0,0,0,0,-202148438,178039550,161010742,61645507,74820251,-450897218,-381958008⟩, ⟨1976562500,1718750000,1847656250,1718750000,1812164306,2011413574,2161010742,2061645507,1783630371,2005645751,2219573974⟩)
        (⟨0,0,0,0,-224609375,176818847,163574218,43457031,98405571,-529693605,-459655762⟩, ⟨1984375000,1679687500,1835937500,1683593750,1790557861,1992126464,2163574218,2043457031,1750823974,2014190673,2258453368⟩))
      (BinTree.of8
        (⟨0,0,0,0,-224609375,135314940,130523681,-2349854,135848998,-584693909,-529800416⟩, ⟨2007812500,1656250000,1847656250,1671875000,1789337158,1955505371,2130523681,1997650146,1728431701,2032451629,2296443939⟩)
        (⟨0,0,0,0,-202148438,141204833,132415771,20721435,113342284,-504676819,-449661255⟩, ⟨2000000000,1695312500,1859375000,1707031250,1811080932,1978912353,2132415771,2020721435,1761543273,2024158477,2259082794⟩)
        (⟨0,0,0,0,-202148438,102294921,101562500,-25878907,150024414,-558227540,-517822266⟩, ⟨2023437500,1671875000,1871093750,1695312500,1809936522,1944580078,2101562500,1974121093,1739379882,2042236328,2293090819⟩)
        (⟨0,0,0,0,-224609375,-17028809,2563476,-152954102,163940429,-698120118,-675354004⟩, ⟨2031250000,1609375000,1859375000,1648437500,1785919189,1839294433,2002563476,1847045898,1682769775,2045867919,2293548583⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,24658202,-93261719,40527343,-589965821,201293945,303222656⟩, ⟨1664062500,2062500000,1707031250,1906250000,1829223632,1894287109,1906738281,2040527343,2068359375,1728393554,1461547851⟩)
        lrZ))))
      (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-157226563,-4989625,-109771729,14556884,-567871094,214763640,297409057⟩, ⟨1679687500,2078125000,1730468750,1929687500,1849922179,1886337280,1890228271,2014556884,2077659606,1739723205,1472312926⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,67459105,-47271729,74859619,-532211304,164413451,276016235⟩, ⟨1687500000,2039062500,1718750000,1894531250,1830482482,1932052612,1952728271,2074859619,2051246643,1750404357,1527244567⟩)
        (⟨0,0,0,0,-179687500,107666015,-3417969,103515625,-479888917,127319335,241943359⟩, ⟨1710937500,2015625000,1730468750,1882812500,1831665039,1967529296,1996582031,2103515625,2033935546,1772338867,1592407226⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,35217285,-66528321,46997070,-511535646,179016113,269592285⟩, ⟨1703125000,2054687500,1742187500,1917968750,1851104735,1921813964,1933471679,2046997070,2060455322,1761505126,1536102294⟩)
        (⟨0,0,0,0,-157226563,72830200,-25421143,76690673,-455718995,141510009,240036010⟩, ⟨1726562500,2031250000,1753906250,1906250000,1852210998,1955001831,1974578857,2076690673,2043052673,1783210754,1599357604⟩)
        (⟨0,0,0,0,-179687500,141906737,38055419,129913330,-427558899,90011596,204010009⟩, ⟨1734375000,1992187500,1742187500,1871093750,1832672119,1997741699,2038055419,2129913330,2015682220,1794197082,1657035827⟩)
        (⟨0,0,0,0,-179687500,174072265,74462890,154052734,-375000001,50520987,162597656⟩, ⟨1757812500,1968750000,1753906250,1859375000,1833618164,2026123046,2074462890,2154052734,1996948242,1815979003,1721130371⟩)
        (⟨0,0,0,0,-157226563,107849121,13549804,101074218,-404449464,103790283,204895019⟩, ⟨1750000000,2007812500,1765625000,1894531250,1853240966,1985900878,2013549804,2101074218,2025451660,1804840087,1662078857⟩)
        (⟨0,0,0,0,-157226563,137420654,49835205,123016357,-353340149,65856933,165405273⟩, ⟨1773437500,1984375000,1777343750,1882812500,1854110717,2011993408,2049835205,2123016357,2007022857,1826393127,1724266051⟩)
        (⟨0,0,0,0,-134765625,5569457,-83648682,21636962,-490341187,191486358,264907836⟩, ⟨1718750000,2070312500,1765625000,1941406250,1871803283,1913864135,1916351318,2021636962,2069862365,1772682189,1545494079⟩)
        (⟨0,0,0,0,-134765625,40588378,-45288086,49194335,-435943605,155914306,234741210⟩, ⟨1742187500,2046875000,1777343750,1929687500,1872833251,1944763183,1954711914,2049194335,2052368164,1794158935,1606842041⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,-21484375,-98632813,-976563,-468627931,200317382,261962890⟩, ⟨1734375000,2085937500,1789062500,1964843750,1892578124,1908203125,1901367187,1999023437,2079345703,1783813476,1552124023⟩)
        (⟨0,0,0,0,-112304688,10940551,-63018799,24444580,-415649415,167690276,231185913⟩, ⟨1757812500,2062500000,1800781250,1953125000,1893531798,1936813354,1936981201,2024444580,2061882019,1805183410,1614860534⟩)
        (⟨0,0,0,0,-134765625,73013305,-9063721,74005126,-382064820,117782592,202835083⟩, ⟨1765625000,2023437500,1789062500,1917968750,1873786926,1973373413,1990936279,2074005126,2034675598,1815559387,1667655944⟩)
        (⟨0,0,0,0,-134765625,102844237,25024414,94238281,-331909181,79437255,166442871⟩, ⟨1789062500,2000000000,1800781250,1906250000,1874664306,1999694824,2025024414,2094238281,2016784667,1836883544,1727935791⟩)
        (⟨0,0,0,0,-112304688,40771484,-29541016,47119140,-363189698,131607055,198669433⟩, ⟨1781250000,2039062500,1812500000,1941406250,1894409179,1963134765,1970458984,2047119140,2044097900,1826354980,1673767089⟩)
        (⟨0,0,0,0,-112304688,68008422,1800537,67047119,-311248780,93231200,164413452⟩, ⟨1804687500,2015625000,1824218750,1929687500,1895210265,1987167358,2001800537,2067047119,2026115417,1847450256,1732139586⟩)
        (⟨0,0,0,0,-179687500,203384398,109222412,165710449,-322212220,10135173,120817323⟩, ⟨1781250000,1945312500,1765625000,1847656250,1834480285,2051986694,2109222412,2165710449,1978027343,1837669372,1784690856⟩)
        (⟨0,0,0,0,-179687500,212463378,133544921,167236328,-269195558,-30607611,75675495⟩, ⟨1804687500,1921875000,1777343750,1835937500,1834747314,2059997558,2133544921,2167236328,1959106445,1859069824,1846130371⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,164916992,81909179,142517089,-302001954,25507778,123291015⟩, ⟨1796875000,1960937500,1789062500,1871093750,1854919433,2036254882,2081909179,2142517089,1988098144,1847869873,1785919189⟩)
        (⟨0,0,0,0,-157226563,183334350,112335205,145751953,-250434876,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855461120,2052505493,2112335205,2145751953,1969100952,1869178771,1846626281⟩)
        (⟨0,0,0,0,-179687500,219985961,145812988,168488718,-217109681,-73455812,30038475⟩, ⟨1828125000,1898437500,1789062500,1824218750,1834968566,2066635131,2145812988,2169128417,1939804077,1880138397,1905391692⟩)
        (⟨0,0,0,0,-179687500,223928832,158039538,163898913,-165039063,-116455079,-17578125⟩, ⟨1851562500,1875000000,1800781250,1812500000,1835205078,2073730468,2158691406,2171386718,1919921875,1900024414,1955200195⟩)
        (⟨0,0,0,0,-157226563,189819335,124877929,146606445,-199218751,-57403565,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855651854,2058227539,2124877929,2146606445,1949981689,1890319824,1905639648⟩)
        (⟨0,0,0,0,-157226563,194488525,136840820,142903010,-148429871,-100269319,-13458252⟩, ⟨1867187500,1890625000,1824218750,1835937500,1855857848,2064407348,2136840820,2147827148,1930145263,1910293579,1956512450⟩)
        (⟨0,0,0,0,-134765625,127746581,56243896,111724853,-282020569,40523409,125518798⟩, ⟨1812500000,1976562500,1812500000,1894531250,1875396728,2021667480,2056243896,2111724853,1998168945,1858131408,1787681579⟩)
        (⟨0,0,0,0,-134765625,150573729,83984375,123901367,-231903077,-219375,82608182⟩, ⟨1835937500,1953125000,1824218750,1882812500,1876068115,2041809082,2083984375,2123901367,1979095458,1879302978,1846893310⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,92651367,31005859,83007812,-262268067,54260253,126586914⟩, ⟨1828125000,1992187500,1835937500,1917968750,1895935058,2008911132,2031005859,2083007812,2007934570,1868469238,1789978027⟩)
        (⟨0,0,0,0,-112304688,112884521,57281494,96038818,-213600159,14439284,84350585⟩, ⟨1851562500,1968750000,1847656250,1906250000,1896530150,2026763916,2057281494,2096038818,1989089965,1889411926,1847282409⟩)
        (⟨0,0,0,0,-134765625,159133910,103332519,123718261,-181678772,-41809083,36971161⟩, ⟨1859375000,1929687500,1835937500,1871093750,1876319885,2049362182,2103332519,2123718261,1960021972,1900260925,1904655456⟩)
        (⟨0,0,0,0,-134765625,164155883,114379882,121060727,-132171632,-84548951,-9887696⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876495361,2054626464,2114379882,2123901367,1940307617,1920501708,1957305908⟩)
        (⟨0,0,0,0,-112304688,127929687,80688476,100463867,-164703370,-26672364,39694717⟩, ⟨1875000000,1945312500,1859375000,1894531250,1896972655,2040039062,2080688476,2100463867,1969940185,1910247802,1903961181⟩)
        (⟨0,0,0,0,-112304688,132858276,91308593,98372065,-116264344,-69293977,-6866456⟩, ⟨1898437500,1921875000,1871093750,1882812500,1897117614,2044387817,2091308593,2099609375,1950408935,1930648803,1957580565⟩)
        (⟨0,0,0,0,-179687500,223928832,163898913,158039538,-116455079,-165039063,-67138672⟩, ⟨1875000000,1851562500,1812500000,1800781250,1835205078,2073730468,2171386718,2158691406,1900024414,1919921875,2003906249⟩)
        (⟨0,0,0,0,-179687500,219985961,168488718,145812988,-73455812,-217109681,-118995667⟩, ⟨1898437500,1828125000,1824218750,1789062500,1834968566,2066635131,2169128417,2145812988,1880138397,1939804077,2052520751⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,136840820,-100269319,-148429871,-62683106⟩, ⟨1890625000,1867187500,1835937500,1824218750,1855857848,2064407348,2147827148,2136840820,1910293579,1930145263,2004867553⟩)
        (⟨0,0,0,0,-157226563,189819335,146606445,124877929,-57403565,-199218751,-115966797⟩, ⟨1914062500,1843750000,1847656250,1812500000,1855651854,2058227539,2146606445,2124877929,1890319824,1949981689,2053131103⟩)
        (⟨0,0,0,0,-179687500,212463378,167236328,133544921,-30607611,-269195558,-180297852⟩, ⟨1921875000,1804687500,1835937500,1777343750,1834747314,2059997558,2167236328,2133544921,1859069824,1959106445,2097900390⟩)
        (⟨0,0,0,0,-179687500,203384398,165710449,109222412,10135173,-322212220,-243423462⟩, ⟨1945312500,1781250000,1847656250,1765625000,1834480285,2051986694,2165710449,2109222412,1837669372,1978027343,2138687133⟩)
        (⟨0,0,0,0,-157226563,183334350,145751953,112335205,-15235007,-250434876,-176193238⟩, ⟨1937500000,1820312500,1859375000,1800781250,1855461120,2052505493,2145751953,2112335205,1869178771,1969100952,2096649169⟩)
        (⟨0,0,0,0,-157226563,164916992,142517089,81909179,25507778,-302001954,-238464356⟩, ⟨1960937500,1796875000,1871093750,1789062500,1854919433,2036254882,2142517089,2081909179,1847869873,1988098144,2138061522⟩)
        (⟨0,0,0,0,-134765625,164155883,121060727,114379882,-84548951,-132171632,-58776856⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876495361,2054626464,2123901367,2114379882,1920501708,1940307617,2005310058⟩)
        (⟨0,0,0,0,-134765625,159133910,123718261,103332519,-41809083,-181678772,-113479615⟩, ⟨1929687500,1859375000,1871093750,1835937500,1876319885,2049362182,2123718261,2103332519,1900260925,1960021972,2053222656⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132858276,98372065,91308593,-69293977,-116264344,-55534363⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897117614,2044387817,2099609375,2091308593,1930648803,1950408935,2005233764⟩)
        (⟨0,0,0,0,-112304688,127929687,100463867,80688476,-26672364,-164703370,-110839844⟩, ⟨1945312500,1875000000,1894531250,1859375000,1896972655,2040039062,2100463867,2080688476,1910247802,1969940185,2051544188⟩)
        (⟨0,0,0,0,-134765625,150573729,123901367,83984375,-219375,-231903077,-172668458⟩, ⟨1953125000,1835937500,1882812500,1824218750,1876068115,2041809082,2123901367,2083984375,1879302978,1979095458,2095428466⟩)
        (⟨0,0,0,0,-134765625,127746581,111724853,56243896,40523409,-282020569,-233047486⟩, ⟨1976562500,1812500000,1894531250,1812500000,1875396728,2021667480,2111724853,2056243896,1858131408,1998168945,2137466430⟩)
        (⟨0,0,0,0,-112304688,112884521,96038818,57281494,14439284,-213600159,-168777466⟩, ⟨1968750000,1851562500,1906250000,1847656250,1896530150,2026763916,2096038818,2057281494,1889411926,1989089965,2094238281⟩)
        (⟨0,0,0,0,-112304688,92651367,83007812,31005859,54260253,-262268067,-227172852⟩, ⟨1992187500,1828125000,1917968750,1835937500,1895935058,2008911132,2083007812,2031005859,1868469238,2007934570,2135070800⟩)
        (⟨0,0,0,0,-179687500,174072265,154052734,74462890,50520987,-375000001,-308227540⟩, ⟨1968750000,1757812500,1859375000,1753906250,1833618164,2026123046,2154052734,2074462890,1815979003,1996948242,2179443358⟩)
        (⟨0,0,0,0,-179687500,141906737,129913330,38055419,90011596,-427558899,-373489380⟩, ⟨1992187500,1734375000,1871093750,1742187500,1832672119,1997741699,2129913330,2038055419,1794197082,2015682220,2220169067⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,137420654,123016357,49835205,65856933,-353340149,-301284791⟩, ⟨1984375000,1773437500,1882812500,1777343750,1854110717,2011993408,2123016357,2049835205,1826393127,2007022857,2179443359⟩)
        (⟨0,0,0,0,-157226563,107849121,101074218,13549804,103790283,-404449464,-364562989⟩, ⟨2007812500,1750000000,1894531250,1765625000,1853240966,1985900878,2101074218,2013549804,1804840087,2025451660,2216949462⟩)
        (⟨0,0,0,0,-179687500,107666015,103515625,-3417969,127319335,-479888917,-439208985⟩, ⟨2015625000,1710937500,1882812500,1730468750,1831665039,1967529296,2103515625,1996582031,1772338867,2033935546,2255737304⟩)
        (⟨0,0,0,0,-179687500,67459105,74859619,-47271729,164413451,-532211304,-505386353⟩, ⟨2039062500,1687500000,1894531250,1718750000,1830482482,1932052612,2074859619,1952728271,1750404357,2051246643,2286354064⟩)
        (⟨0,0,0,0,-157226563,72830200,76690673,-25421143,141510009,-455718995,-428298951⟩, ⟨2031250000,1726562500,1906250000,1753906250,1852210998,1955001831,2076690673,1974578857,1783210754,2043052673,2249259948⟩)
        (⟨0,0,0,0,-157226563,35217285,46997070,-66528321,179016113,-511535646,-492492676⟩, ⟨2054687500,1703125000,1917968750,1742187500,1851104735,1921813964,2046997070,1933471679,1761505126,2060455322,2277984618⟩)
        (⟨0,0,0,0,-134765625,102844237,94238281,25024414,79437255,-331909181,-293884278⟩, ⟨2000000000,1789062500,1906250000,1800781250,1874664306,1999694824,2094238281,2025024414,1836883544,2016784667,2176727294⟩)
        (⟨0,0,0,0,-134765625,73013305,74005126,-9063721,117782592,-382064820,-355178834⟩, ⟨2023437500,1765625000,1917968750,1789062500,1873786926,1973373413,2074005126,1990936279,1815559387,2034675598,2210823059⟩))))))
      (.node (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,68008422,67047119,1800537,93231200,-311248780,-286026001⟩, ⟨2015625000,1804687500,1929687500,1824218750,1895210265,1987167358,2067047119,2001800537,1847450256,2026115417,2171043395⟩)
        (⟨0,0,0,0,-112304688,40771484,47119140,-29541016,131607055,-363189698,-345336915⟩, ⟨2039062500,1781250000,1941406250,1812500000,1894409179,1963134765,2047119140,1970458984,1826354980,2044097900,2204437255⟩)
        (⟨0,0,0,0,-134765625,40588378,49194335,-45288086,155914306,-435943605,-416931153⟩, ⟨2046875000,1742187500,1929687500,1777343750,1872833251,1944763183,2049194335,1954711914,1794158935,2052368164,2241882323⟩)
        (⟨0,0,0,0,-134765625,5569457,21636962,-83648682,191486358,-490341187,-479141236⟩, ⟨2070312500,1718750000,1941406250,1765625000,1871803283,1913864135,2021636962,1916351318,1772682189,2069862365,2271278381⟩)
        (⟨0,0,0,0,-112304688,10940551,24444580,-63018799,167690276,-415649415,-405761719⟩, ⟨2062500000,1757812500,1953125000,1800781250,1893531798,1936813354,2024444580,1936981201,1805183410,2061882019,2236167907⟩)
        (⟨0,0,0,0,-112304688,-21484375,-976563,-98632813,200317382,-468627931,-470947266⟩, ⟨2085937500,1734375000,1964843750,1789062500,1892578124,1908203125,1999023437,1901367187,1783813476,2079345703,2265869140⟩)
        (⟨0,0,0,0,-179687500,24658202,40527343,-93261719,201293945,-589965821,-572021485⟩, ⟨2062500000,1664062500,1906250000,1707031250,1829223632,1894287109,2040527343,1906738281,1728393554,2068359375,2312744140⟩)
        lrZ)
      (BinTree.of8
        (⟨0,0,0,0,-157226563,-4989625,14556884,-109771729,214763640,-567871094,-557144166⟩, ⟨2078125000,1679687500,1929687500,1730468750,1849922179,1886337280,2014556884,1890228271,1739723205,2077659606,2305046081⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-89843750,-16113282,-78613282,2441406,-394836427,175720214,228759765⟩, ⟨1773437500,2078125000,1824218750,1976562500,1914306640,1931152343,1921386718,2002441406,2071411132,1815856933,1618225097⟩)
        lrZ
        (⟨0,0,0,0,-67382813,-40573121,-92071534,-16815186,-378356934,183998107,227005004⟩, ⟨1789062500,2093750000,1847656250,2000000000,1935157775,1927780151,1907928466,1983184814,2081138610,1826339721,1621856688⟩)
        (⟨0,0,0,0,-89843750,11123656,-47882081,22979736,-343795777,142173766,196243286⟩, ⟨1796875000,2054687500,1835937500,1964843750,1915107727,1955184936,1952117919,2022979736,2053672790,1837226867,1679244994⟩)
        (⟨0,0,0,0,-89843750,35766601,-19287110,40771484,-293273927,106323242,161376953⟩, ⟨1820312500,2031250000,1847656250,1953125000,1915832519,1976928710,1980712890,2040771484,2035644531,1858093261,1736877441⟩))
      (BinTree.of8
        (⟨0,0,0,0,-67382813,-15930176,-64086915,1586914,-325836183,150970458,194396972⟩, ⟨1812500000,2070312500,1859375000,1988281250,1935882567,1949523925,1935913085,2001586914,2063323974,1847564697,1681427001⟩)
        (⟨0,0,0,0,-67382813,6118774,-38238526,17242431,-274780274,116432189,159805297⟩, ⟨1835937500,2046875000,1871093750,1976562500,1936531066,1968978881,1961761474,2017242431,2045280456,1868606567,1739562987⟩)
        lrZ
        (⟨0,0,0,0,-44921875,-40390016,-82336426,-17059327,-309341431,160346984,194168090⟩, ⟨1828125000,2085937500,1882812500,2011718750,1956733703,1946151733,1917663574,1982940673,2073204040,1858062744,1685043334⟩)
        (⟨0,0,0,0,-44921875,-20935060,-55541993,-3540040,-258941651,126098632,159118652⟩, ⟨1851562500,2062500000,1894531250,2000000000,1957305908,1963317871,1944458007,1996459960,2055084228,1878936767,1741729736⟩)
        lrZ
        (⟨0,0,0,0,-22460938,-50582886,-77514649,-23559571,-242187500,137153624,160415649⟩, ⟨1867187500,2078125000,1917968750,2023437500,1978004455,1955368041,1922485351,1976440429,2065116882,1889297485,1743347167⟩)
        (⟨0,0,0,0,-89843750,57815551,7171630,55816650,-243270875,67855834,124771118⟩, ⟨1843750000,2007812500,1859375000,1941406250,1916481018,1996383666,2007171630,2055816650,2017372131,1878883361,1792808532⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,77270507,31494140,67382812,-195526124,28259277,85327148⟩, ⟨1867187500,1984375000,1871093750,1929687500,1917053222,2013549804,2031494140,2067382812,1998901367,1899597167,1848205566⟩)
        (⟨0,0,0,0,-67382813,25573730,-14526368,30151367,-226196290,80291748,122863769⟩, ⟨1859375000,2023437500,1882812500,1964843750,1937103270,1986145019,1985473632,2030151367,2027008056,1889373779,1796173095⟩)
        (⟨0,0,0,0,-67382813,42434692,7049560,40313720,-178131104,41656493,83908081⟩, ⟨1882812500,2000000000,1894531250,1953125000,1937599181,2001022338,2007049560,2040313720,2008445739,1909858703,1849662780⟩)
        (⟨0,0,0,0,-89843750,92834472,52947998,75958251,-148078919,-12358786,41900634⟩, ⟨1890625000,1960937500,1882812500,1917968750,1917510986,2027282714,2052947998,2075958251,1979858398,1920234680,1903068541⟩)
        (⟨0,0,0,0,-89843750,100097655,67626953,74837023,-100708009,-54504395,-4394532⟩, ⟨1914062500,1937500000,1894531250,1906250000,1917724609,2033691406,2067626953,2074951171,1960449218,1940734863,1956970214⟩)
        (⟨0,0,0,0,-67382813,56701660,26489257,47363281,-131683351,1434326,42663574⟩, ⟨1906250000,1976562500,1906250000,1941406250,1938018798,2013610839,2026489257,2047363281,1989685058,1930267333,1902618408⟩)
        (⟨0,0,0,0,-67382813,66818237,43243408,49926757,-85502625,-40180207,-2475960⟩, ⟨1929687500,1953125000,1917968750,1929687500,1938316344,2022537231,2043243408,2049926757,1970428466,1950599670,1955039977⟩)
        (⟨0,0,0,0,-44921875,-4074098,-34088135,7232666,-209732056,90400695,122085571⟩, ⟨1875000000,2039062500,1906250000,1988281250,1957801818,1978195190,1965911865,2007232666,2036735534,1899627685,1796981811⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,10192870,-15258790,15258789,-161956788,53253173,83068847⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958221435,1990783691,1984741210,2015258789,2018157958,1920135498,1850799560⟩)
        (⟨0,0,0,0,-22460938,-33203125,-55419922,-12939454,-193908692,101684570,122924804⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978515624,1970703125,1944580078,1987060546,2046691894,1909973144,1798645019⟩)
        (⟨0,0,0,0,-22460938,-19454957,-36621094,-7049561,-146820069,64765929,83450317⟩, ⟨1914062500,2031250000,1941406250,2000000000,1978919982,1982833862,1963378906,1992950439,2028038024,1930313110,1851501464⟩)
        (⟨0,0,0,0,-44921875,-15563965,-26977540,-14038086,-116088868,-28289795,-5920411⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958526611,1986267089,1973022460,1985961914,1979705810,1940338134,1899505615⟩)
        (⟨0,0,0,0,-89843750,100097655,74837023,67626953,-54504395,-100708009,-53344727⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917724609,2033691406,2074951171,2067626953,1940734863,1960449218,2004638671⟩)
        (⟨0,0,0,0,-89843750,92834472,75958251,52947998,-12358786,-148078919,-108474732⟩, ⟨1960937500,1890625000,1917968750,1882812500,1917510986,2027282714,2075958251,2052947998,1920234680,1979858398,2049758911⟩)
        (⟨0,0,0,0,-67382813,66818237,49926757,43243408,-40180207,-85502625,-52139283⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938316344,2022537231,2049926757,2043243408,1950599670,1970428466,2003524780⟩)
        (⟨0,0,0,0,-67382813,56701660,47363281,26489257,1434326,-131683351,-105651856⟩, ⟨1976562500,1906250000,1941406250,1906250000,1938018798,2013610839,2047363281,2026489257,1930267333,1989685058,2047454833⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,77270507,67382812,31494140,28259277,-195526124,-164428711⟩, ⟨1984375000,1867187500,1929687500,1871093750,1917053222,2013549804,2067382812,2031494140,1899597167,1998901367,2091979979⟩)
        (⟨0,0,0,0,-89843750,57815551,55816650,7171630,67855834,-243270875,-220840455⟩, ⟨2007812500,1843750000,1941406250,1859375000,1916481018,1996383666,2055816650,2007171630,1878883361,2017372131,2129920959⟩)
        (⟨0,0,0,0,-67382813,42434692,40313720,7049560,41656493,-178131104,-159622193⟩, ⟨2000000000,1882812500,1953125000,1894531250,1937599181,2001022338,2040313720,2007049560,1909858703,2008445739,2087455749⟩)
        (⟨0,0,0,0,-67382813,25573730,30151367,-14526368,80291748,-226196290,-214599610⟩, ⟨2023437500,1859375000,1964843750,1882812500,1937103270,1986145019,2030151367,1985473632,1889373779,2027008056,2125518798⟩)
        (⟨0,0,0,0,-44921875,-15563965,-14038086,-26977540,-28289795,-116088868,-102783204⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958526611,1986267089,1985961914,1973022460,1940338134,1979705810,1993988037⟩)
        (⟨0,0,0,0,-44921875,10192870,15258789,-15258790,53253173,-161956788,-155578614⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958221435,1990783691,2015258789,1984741210,1920135498,2018157958,2083892821⟩)
        (⟨0,0,0,0,-44921875,-4074098,7232666,-34088135,90400695,-209732056,-210479737⟩, ⟨2039062500,1875000000,1988281250,1906250000,1957801818,1978195190,2007232666,1965911865,1899627685,2036735534,2122047424⟩)
        (⟨0,0,0,0,-22460938,-19454957,-7049561,-36621094,64765929,-146820069,-151611329⟩, ⟨2031250000,1914062500,2000000000,1941406250,1978919982,1982833862,1992950439,1963378906,1930313110,2028038024,2081611633⟩))
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-33203125,-12939454,-55419922,101684570,-193908692,-205932618⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978515624,1970703125,1987060546,1944580078,1909973144,2046691894,2120300292⟩)
        (⟨0,0,0,0,-89843750,35766601,40771484,-19287110,106323242,-293273927,-277709961⟩, ⟨2031250000,1820312500,1953125000,1847656250,1915832519,1976928710,2040771484,1980712890,1858093261,2035644531,2165649413⟩)
        (⟨0,0,0,0,-89843750,11123656,22979736,-47882081,142173766,-343795777,-337554932⟩, ⟨2054687500,1796875000,1964843750,1835937500,1915107727,1955184936,2022979736,1952117919,1837226867,2053672790,2199714660⟩)
        (⟨0,0,0,0,-67382813,6118774,17242431,-38238526,116432189,-274780274,-272460938⟩, ⟨2046875000,1835937500,1976562500,1871093750,1936531066,1968978881,2017242431,1961761474,1868606567,2045280456,2161415100⟩)
        (⟨0,0,0,0,-67382813,-15930176,1586914,-64086915,150970458,-325836183,-331726075⟩, ⟨2070312500,1812500000,1988281250,1859375000,1935882567,1949523925,2001586914,1935913085,1847564697,2063323974,2195220946⟩)
        (⟨0,0,0,0,-89843750,-16113282,2441406,-78613282,175720214,-394836427,-399780274⟩, ⟨2078125000,1773437500,1976562500,1824218750,1914306640,1931152343,2002441406,1921386718,1815856933,2071411132,2231079101⟩)
        lrZ
        (⟨0,0,0,0,-67382813,-40573121,-16815186,-92071534,183998107,-378356934,-392395020⟩, ⟨2093750000,1789062500,2000000000,1847656250,1935157775,1927780151,1983184814,1907928466,1826339721,2081138610,2227119445⟩)))))
      (.node (.node (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-44921875,-20935060,-3540040,-55541993,126098632,-258941651,-266784668⟩, ⟨2062500000,1851562500,2000000000,1894531250,1957305908,1963317871,1996459960,1944458007,1878936767,2055084228,2158294677⟩)
        (⟨0,0,0,0,-44921875,-40390016,-17059327,-82336426,160346984,-309341431,-324493409⟩, ⟨2085937500,1828125000,2011718750,1882812500,1956733703,1946151733,1982940673,1917663574,1858062744,2073204040,2192634582⟩)
        (⟨0,0,0,0,-22460938,-50582886,-23559571,-77514649,137153624,-242187500,-262451172⟩, ⟨2078125000,1867187500,2023437500,1917968750,1978004455,1955368041,1976440429,1922485351,1889297485,2065116882,2157081604⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,0,-113769532,-117187500,-82031250,-179565430,67016601,70068359⟩, ⟨1906250000,2046875000,1953125000,2023437500,1998779296,1936035156,1882812500,1917968750,2036254882,1919433593,1791015625⟩)
        (⟨0,0,0,0,0,-87829590,-80444336,-69946290,-86883545,-6713868,-9033204⟩, ⟨1953125000,2000000000,1976562500,2000000000,1999542236,1958923339,1919555664,1930053710,1998931884,1960174560,1896331787⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,0,-87829590,-69946290,-80444336,-6713868,-86883545,-99670411⟩, ⟨2000000000,1953125000,2000000000,1976562500,1999542236,1958923339,1930053710,1919555664,1960174560,1998931884,1985443115⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,0,-113769532,-82031250,-117187500,67016601,-179565430,-207031250⟩, ⟨2046875000,1906250000,2023437500,1953125000,1998779296,1936035156,1917968750,1882812500,1919433593,2036254882,2062866210⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))
      lrZ32)))

private theorem check_hull_1 : allPow2 8 0 (fun i => !(1 < killRound i) || boxInHull (boxAt i) hull_1) = true := by decide

private theorem check_lr_1_0 : allPow2 5 0 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true := by decide

private theorem check_lr_1_1 : allPow2 5 32 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true := by decide

private theorem check_lr_1_2 : allPow2 5 64 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true := by decide

private theorem check_lr_1_3 : allPow2 5 96 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true := by decide

private theorem check_lr_1_4 : allPow2 5 128 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true := by decide

private theorem check_lr_1_5 : allPow2 5 160 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true := by decide

private theorem check_lr_1_6 : allPow2 5 192 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true := by decide

private theorem check_lr_1_7 : allPow2 5 224 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true := by decide

private theorem check_lr_1 : allPow2 8 0 (fun i => !(1 < killRound i) || btGet lrZ lrTbl_1 8 i == computeLR (boxAt i) hull_1) = true :=
  allPow2_8_of_5 check_lr_1_0 check_lr_1_1 check_lr_1_2 check_lr_1_3 check_lr_1_4 check_lr_1_5 check_lr_1_6 check_lr_1_7

private theorem check_kills_1_0 : allPow2 6 0 (fun i => !(killRound i == 2) || checkKilledAt 1 hull_1 lrTbl_1 i) = true := by decide

private theorem check_kills_1_1 : allPow2 6 64 (fun i => !(killRound i == 2) || checkKilledAt 1 hull_1 lrTbl_1 i) = true := by decide

private theorem check_kills_1_2 : allPow2 6 128 (fun i => !(killRound i == 2) || checkKilledAt 1 hull_1 lrTbl_1 i) = true := by decide

private theorem check_kills_1_3 : allPow2 6 192 (fun i => !(killRound i == 2) || checkKilledAt 1 hull_1 lrTbl_1 i) = true := by decide

private theorem check_kills_1 : allPow2 8 0 (fun i => !(killRound i == 2) || checkKilledAt 1 hull_1 lrTbl_1 i) = true :=
  allPow2_8_of_6 check_kills_1_0 check_kills_1_1 check_kills_1_2 check_kills_1_3

def hull_2 : List Pt32 := [(-20, -14), (-4, -14), (4, -8), (4, 8), (-4, 14), (-20, 14)]

def lrTbl_2 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node (.node (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-224609375,206390380,85571289,177124023,-509185792,98405571,237365722⟩, ⟨1679687500,1984375000,1683593750,1835937500,1791427612,2018218994,2085571289,2177124023,2014190673,1754394531,1609039306⟩)
        lrZ
        (⟨0,0,0,0,-202148438,178558349,67550659,155349731,-487819672,113342284,241333007⟩, ⟨1695312500,2000000000,1707031250,1859375000,1812179564,2011871337,2067550659,2155349731,2024158477,1764598846,1610607146⟩)
        (⟨0,0,0,0,-224609375,227920531,110916137,192306518,-454380036,58733702,197296142⟩, ⟨1703125000,1960937500,1695312500,1824218750,1792060852,2037216186,2110916137,2192306518,1995422363,1776401519,1675159453⟩)))
      (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-202148438,198272705,91857910,168884277,-434280397,74820251,200622558⟩, ⟨1718750000,1976562500,1718750000,1847656250,1812759398,2029266357,2091857910,2168884277,2005645751,1786422729,1675186157⟩)
        (⟨0,0,0,0,-202148438,217468261,115158081,181716918,-380764008,34791410,159851074⟩, ⟨1742187500,1953125000,1730468750,1835937500,1813323974,2046203613,2115158081,2181716918,1986801147,1808147430,1739025115⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,138183593,185791015,-327270509,-5594402,116608192⟩, ⟨1765625000,1929687500,1742187500,1824218750,1813781737,2059936523,2138183593,2185791015,1967956542,1828765869,1795623779⟩))
      (BinTree.of8
        (⟨0,0,0,0,-202148438,241073608,152954101,188354492,-274219513,-46676637,71466364⟩, ⟨1789062500,1906250000,1753906250,1812500000,1814018249,2067031860,2152954101,2188354492,1949111938,1849338531,1849857329⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,252476806,178189061,184048436,-180454255,-133106233,-22247315⟩, ⟨1835937500,1859375000,1777343750,1789062500,1814537047,2082595825,2179931640,2194030761,1909637451,1889694213,1953369140⟩))))
      (.node (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,252476806,184048436,178189061,-133106233,-180454255,-72143555⟩, ⟨1859375000,1835937500,1789062500,1777343750,1814537047,2082595825,2194030761,2179931640,1889694213,1909637451,2002426147⟩)
        lrZ
        lrZ
        lrZ)
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,241073608,188354492,152954101,-46676637,-274219513,-178977967⟩, ⟨1906250000,1789062500,1812500000,1753906250,1814018249,2067031860,2188354492,2152954101,1849338531,1949111938,2099182128⟩)
        (⟨0,0,0,0,-202148438,233032226,185791015,138183593,-5594402,-327270509,-234191895⟩, ⟨1929687500,1765625000,1824218750,1742187500,1813781737,2059936523,2185791015,2138183593,1828765869,1967956542,2139343261⟩)
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-224609375,227920531,192306518,110916137,58733702,-454380036,-362846375⟩, ⟨1960937500,1703125000,1824218750,1695312500,1792060852,2037216186,2192306518,2110916137,1776401519,1995422363,2219009399⟩)
        (⟨0,0,0,0,-202148438,217468261,181716918,115158081,34791410,-380764008,-293769837⟩, ⟨1953125000,1742187500,1835937500,1730468750,1813323974,2046203613,2181716918,2115158081,1808147430,1986801147,2179473876⟩)
        (⟨0,0,0,0,-202148438,198272705,168884277,91857910,74820251,-434280397,-358978272⟩, ⟨1976562500,1718750000,1847656250,1718750000,1812759398,2029266357,2168884277,2091857910,1786422729,2005645751,2219573974⟩)
        (⟨0,0,0,0,-224609375,206390380,177124023,85571289,98405571,-509185792,-430358887⟩, ⟨1984375000,1679687500,1835937500,1683593750,1791427612,2018218994,2177124023,2085571289,1754394531,2014190673,2258453368⟩))
      (BinTree.of8
        lrZ
        (⟨0,0,0,0,-202148438,178558349,155349731,67550659,113342284,-487819672,-424873353⟩, ⟨2000000000,1695312500,1859375000,1707031250,1812179564,2011871337,2155349731,2067550659,1764598846,2024158477,2259082794⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ))))
      (.node (.node (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,151245116,37597656,134277343,-466430665,127319335,241943359⟩, ⟨1710937500,2015625000,1730468750,1882812500,1832946777,2005981445,2037597656,2134277343,2033935546,1774902343,1612915039⟩))
      (BinTree.of8
        lrZ
        (⟨0,0,0,0,-157226563,110961914,9872436,113174438,-445018769,141510009,241798400⟩, ⟨1726562500,2031250000,1753906250,1906250000,1853332519,1988647460,2009872436,2113174438,2043796539,1785305023,1615962981⟩)
        (⟨0,0,0,0,-179687500,169143676,73074340,146163940,-414157868,90011596,204010009⟩, ⟨1734375000,1992187500,1742187500,1871093750,1833473205,2021774291,2073074340,2146163940,2015682220,1796543121,1675952910⟩)
        (⟨0,0,0,0,-179687500,186523437,94604492,157348632,-361907960,50520987,162597656⟩, ⟨1757812500,1968750000,1753906250,1859375000,1833984375,2037109375,2094604492,2157348632,1996948242,1818084716,1738250732⟩)
        (⟨0,0,0,0,-157226563,140533447,44311523,124145507,-394012452,103790283,204895019⟩, ⟨1750000000,2007812500,1765625000,1894531250,1854202270,2014739990,2044311523,2124145507,2025451660,1806762695,1677459716⟩)
        (⟨0,0,0,0,-157226563,156097412,74325561,133682250,-343029023,65856933,165405273⟩, ⟨1773437500,1984375000,1777343750,1882812500,1854660033,2028472900,2074325561,2133682250,2007022857,1828121185,1738216399⟩)
        lrZ
        (⟨0,0,0,0,-134765625,73272704,-15625000,81054687,-423583985,155914306,242431640⟩, ⟨1742187500,2046875000,1777343750,1929687500,1873794555,1973602294,1984375000,2081054687,2053741455,1795806884,1619750976⟩)))
      (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-112304688,38177490,-38894654,51589965,-402126313,167690276,243843078⟩, ⟨1757812500,2062500000,1800781250,1953125000,1894332885,1960845947,1961105346,2051589965,2063770294,1806407928,1624279021⟩)
        (⟨0,0,0,0,-134765625,101028441,16799926,100875854,-373844147,117782592,204826354⟩, ⟨1765625000,2023437500,1789062500,1917968750,1874610900,1998092651,2016799926,2100875854,2035305023,1817081451,1679706572⟩)
        (⟨0,0,0,0,-134765625,126190185,46997070,110717773,-324127198,79437255,166442871⟩, ⟨1789062500,2000000000,1800781250,1906250000,1875350952,2020294189,2046997070,2110717773,2016784667,1838256835,1738922119⟩)
        (⟨0,0,0,0,-112304688,64117431,-8483887,70007324,-353652955,131607055,205535888⟩, ⟨1781250000,2039062500,1812500000,1941406250,1895095824,1983734130,1991516113,2070007324,2045242309,1827499389,1682693481⟩)
        (⟨0,0,0,0,-112304688,87463378,19699096,85769653,-305202485,93231200,166450500⟩, ⟨1804687500,2015625000,1824218750,1929687500,1895782470,2004333496,2019699096,2085769653,2026630401,1848491668,1740367888⟩)
        (⟨0,0,0,0,-179687500,203384398,115859985,165710449,-309680939,10135173,120817323⟩, ⟨1781250000,1945312500,1765625000,1847656250,1834480285,2051986694,2115859985,2165710449,1978027343,1839214324,1798671721⟩)
        (⟨0,0,0,0,-179687500,212463378,133544921,167236328,-257476808,-30607611,75675495⟩, ⟨1804687500,1921875000,1777343750,1835937500,1834747314,2059997558,2133544921,2167236328,1959106445,1859664916,1851913452⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,171142578,93811035,142517089,-292068482,25507778,123291015⟩, ⟨1796875000,1960937500,1789062500,1871093750,1855102538,2041748046,2093811035,2142517089,1988098144,1849380493,1798233032⟩)
        (⟨0,0,0,0,-157226563,183334350,113021850,145751953,-241130829,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855461120,2052505493,2113021850,2145751953,1969100952,1869968414,1853733062⟩)
        (⟨0,0,0,0,-179687500,219985961,145812988,168488718,-209728241,-73455812,30038475⟩, ⟨1828125000,1898437500,1789062500,1824218750,1834968566,2066635131,2145812988,2169128417,1939804077,1880138397,1905391692⟩)
        (⟨0,0,0,0,-179687500,223928832,158039538,163898913,-163208009,-116455079,-17578125⟩, ⟨1851562500,1875000000,1800781250,1812500000,1835205078,2073730468,2158691406,2171386718,1919921875,1900024414,1955200195⟩)
        (⟨0,0,0,0,-157226563,189819335,124877929,146606445,-192352296,-57403565,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855651854,2058227539,2124877929,2146606445,1949981689,1890319824,1906219482⟩)
        (⟨0,0,0,0,-157226563,194488525,136840820,142903010,-146427155,-100269319,-13458252⟩, ⟨1867187500,1890625000,1824218750,1835937500,1855857848,2064407348,2136840820,2147827148,1930145263,1910293579,1956512450⟩)
        (⟨0,0,0,0,-134765625,139419555,72036743,117904663,-274433136,40523409,125518798⟩, ⟨1812500000,1976562500,1812500000,1894531250,1875740051,2031967163,2072036743,2117904663,1998168945,1859333038,1797397613⟩)
        (⟨0,0,0,0,-134765625,152130126,89477539,123901367,-224761964,-219375,82608182⟩, ⟨1835937500,1953125000,1824218750,1882812500,1876113891,2043182373,2089477539,2123901367,1979095458,1880249023,1855133056⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,108215332,45654296,93994140,-256774903,54260253,126586914⟩, ⟨1828125000,1992187500,1835937500,1917968750,1896392821,2022644042,2045654296,2093994140,2007934570,1869384765,1797302246⟩)
        (⟨0,0,0,0,-112304688,119110107,66207885,98831176,-208370209,14439284,84350585⟩, ⟨1851562500,1968750000,1847656250,1906250000,1896713256,2032257080,2066207885,2098831176,1989089965,1890178680,1853496551⟩)
        (⟨0,0,0,0,-134765625,159133910,103332519,123718261,-175441742,-41809083,36971161⟩, ⟨1859375000,1929687500,1835937500,1871093750,1876319885,2049362182,2103332519,2123718261,1960021972,1900478363,1906810759⟩)
        (⟨0,0,0,0,-134765625,164155883,114379882,121060727,-130111695,-84548951,-9887696⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876495361,2054626464,2114379882,2123901367,1940307617,1920501708,1957305908⟩)
        (⟨0,0,0,0,-112304688,127929687,81176757,100463867,-159988404,-26672364,39694717⟩, ⟨1875000000,1945312500,1859375000,1894531250,1896972655,2040039062,2081176757,2100463867,1969940185,1910614013,1907165527⟩)
        (⟨0,0,0,0,-112304688,132858276,91308593,98372065,-114261628,-69293977,-6866456⟩, ⟨1898437500,1921875000,1871093750,1882812500,1897117614,2044387817,2091308593,2099609375,1950408935,1930648803,1957580565⟩)
        (⟨0,0,0,0,-179687500,223928832,163898913,158039538,-116455079,-163208009,-67138672⟩, ⟨1875000000,1851562500,1812500000,1800781250,1835205078,2073730468,2171386718,2158691406,1900024414,1919921875,2003906249⟩)
        (⟨0,0,0,0,-179687500,219985961,168488718,145812988,-73455812,-209728241,-118995667⟩, ⟨1898437500,1828125000,1824218750,1789062500,1834968566,2066635131,2169128417,2145812988,1880138397,1939804077,2052520751⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,136840820,-100269319,-146427155,-62683106⟩, ⟨1890625000,1867187500,1835937500,1824218750,1855857848,2064407348,2147827148,2136840820,1910293579,1930145263,2004867553⟩)
        (⟨0,0,0,0,-157226563,189819335,146606445,124877929,-57403565,-192352296,-114807129⟩, ⟨1914062500,1843750000,1847656250,1812500000,1855651854,2058227539,2146606445,2124877929,1890319824,1949981689,2053131103⟩)
        (⟨0,0,0,0,-179687500,212463378,167236328,133544921,-30607611,-257476808,-173492432⟩, ⟨1921875000,1804687500,1835937500,1777343750,1834747314,2059997558,2167236328,2133544921,1859664916,1959106445,2097900390⟩)
        (⟨0,0,0,0,-179687500,203384398,165710449,115859985,10135173,-309680939,-227928162⟩, ⟨1945312500,1781250000,1847656250,1765625000,1834480285,2051986694,2165710449,2115859985,1839214324,1978027343,2138687133⟩)
        (⟨0,0,0,0,-157226563,183334350,145751953,113021850,-15235007,-241130829,-168296814⟩, ⟨1937500000,1820312500,1859375000,1800781250,1855461120,2052505493,2145751953,2113021850,1869968414,1969100952,2096649169⟩)
        (⟨0,0,0,0,-157226563,171142578,142517089,93811035,25507778,-292068482,-225921631⟩, ⟨1960937500,1796875000,1871093750,1789062500,1855102538,2041748046,2142517089,2093811035,1849380493,1988098144,2138061522⟩)
        (⟨0,0,0,0,-134765625,164155883,121060727,114379882,-84548951,-130111695,-58776856⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876495361,2054626464,2123901367,2114379882,1920501708,1940307617,2005310058⟩)
        (⟨0,0,0,0,-134765625,159133910,123718261,103332519,-41809083,-175441742,-110908509⟩, ⟨1929687500,1859375000,1871093750,1835937500,1876319885,2049362182,2123718261,2103332519,1900478363,1960021972,2053222656⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132858276,98372065,91308593,-69293977,-114261628,-55534363⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897117614,2044387817,2099609375,2091308593,1930648803,1950408935,2005233764⟩)
        (⟨0,0,0,0,-112304688,127929687,100463867,81176757,-26672364,-159988404,-107299805⟩, ⟨1945312500,1875000000,1894531250,1859375000,1896972655,2040039062,2100463867,2081176757,1910614013,1969940185,2051544188⟩)
        (⟨0,0,0,0,-134765625,152130126,123901367,89477539,-219375,-224761964,-164245606⟩, ⟨1953125000,1835937500,1882812500,1824218750,1876113891,2043182373,2123901367,2089477539,1880249023,1979095458,2095428466⟩)
        (⟨0,0,0,0,-134765625,139419555,117904663,72036743,40523409,-274433136,-223228455⟩, ⟨1976562500,1812500000,1894531250,1812500000,1875740051,2031967163,2117904663,2072036743,1859333038,1998168945,2137466430⟩)
        (⟨0,0,0,0,-112304688,119110107,98831176,66207885,14439284,-208370209,-162483216⟩, ⟨1968750000,1851562500,1906250000,1847656250,1896713256,2032257080,2098831176,2066207885,1890178680,1989089965,2094238281⟩)
        (⟨0,0,0,0,-112304688,108215332,93994140,45654296,54260253,-256774903,-219848633⟩, ⟨1992187500,1828125000,1917968750,1835937500,1896392821,2022644042,2093994140,2045654296,1869384765,2007934570,2135070800⟩)
        (⟨0,0,0,0,-179687500,186523437,157348632,94604492,50520987,-361907960,-290832520⟩, ⟨1968750000,1757812500,1859375000,1753906250,1833984375,2037109375,2157348632,2094604492,1818084716,1996948242,2179443358⟩)
        (⟨0,0,0,0,-179687500,169143676,146163940,73074340,90011596,-414157868,-354423523⟩, ⟨1992187500,1734375000,1871093750,1742187500,1833473205,2021774291,2146163940,2073074340,1796543121,2015682220,2220169067⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,156097412,133682250,74325561,65856933,-343029023,-287208558⟩, ⟨1984375000,1773437500,1882812500,1777343750,1854660033,2028472900,2133682250,2074325561,1828121185,2007022857,2179443359⟩)
        (⟨0,0,0,0,-157226563,140533447,124145507,44311523,103790283,-394012452,-349182129⟩, ⟨2007812500,1750000000,1894531250,1765625000,1854202270,2014739990,2124145507,2044311523,1806762695,2025451660,2216949462⟩)
        (⟨0,0,0,0,-179687500,151245116,134277343,37597656,127319335,-466430665,-418701172⟩, ⟨2015625000,1710937500,1882812500,1730468750,1832946777,2005981445,2134277343,2037597656,1774902343,2033935546,2255737304⟩)
        lrZ
        (⟨0,0,0,0,-157226563,110961914,113174438,9872436,141510009,-445018769,-411842347⟩, ⟨2031250000,1726562500,1906250000,1753906250,1853332519,1988647460,2113174438,2009872436,1785305023,2043796539,2253116607⟩)
        lrZ
        (⟨0,0,0,0,-134765625,126190185,110717773,46997070,79437255,-324127198,-282897950⟩, ⟨2000000000,1789062500,1906250000,1800781250,1875350952,2020294189,2110717773,2046997070,1838256835,2016784667,2176727294⟩)
        (⟨0,0,0,0,-134765625,101028441,100875854,16799926,117782592,-373844147,-343254090⟩, ⟨2023437500,1765625000,1917968750,1789062500,1874610900,1998092651,2100875854,2016799926,1817081451,2035305023,2214336395⟩))))))
      (.node (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,87463378,85769653,19699096,93231200,-305202485,-277900696⟩, ⟨2015625000,1804687500,1929687500,1824218750,1895782470,2004333496,2085769653,2019699096,1848491668,2026630401,2174121856⟩)
        (⟨0,0,0,0,-112304688,64117431,70007324,-8483887,131607055,-353652955,-336639405⟩, ⟨2039062500,1781250000,1941406250,1812500000,1895095824,1983734130,2070007324,1991516113,1827499389,2045242309,2212448119⟩)
        (⟨0,0,0,0,-134765625,73272704,81054687,-15625000,155914306,-423583985,-404296875⟩, ⟨2046875000,1742187500,1929687500,1777343750,1873794555,1973602294,2081054687,1984375000,1795806884,2053741455,2251220702⟩)
        lrZ
        (⟨0,0,0,0,-112304688,38177490,51589965,-38894654,167690276,-402126313,-396064759⟩, ⟨2062500000,1757812500,1953125000,1800781250,1894332885,1960845947,2051589965,1961105346,1806407928,2063770294,2250049591⟩)
        lrZ
        lrZ
        lrZ)
      lrZ8)
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-89843750,5676269,-59936524,24780273,-380645753,179718017,243591308⟩, ⟨1773437500,2078125000,1824218750,1976562500,1914947509,1950378417,1940063476,2024780273,2073150634,1817108154,1629547119⟩)
        lrZ
        (⟨0,0,0,0,-67382813,-24230958,-78750611,625610,-367633820,191860198,239845275⟩, ⟨1789062500,2093750000,1847656250,2000000000,1935638427,1942199707,1921249389,2000625610,2082614898,1827907562,1635555266⟩)
        (⟨0,0,0,0,-89843750,29800414,-31539917,41793823,-333438874,143375396,207023620⟩, ⟨1796875000,2054687500,1835937500,1964843750,1915657043,1971664428,1968460083,2041793823,2055080413,1838016510,1686420440⟩)
        (⟨0,0,0,0,-89843750,51330565,-5371094,56152343,-286254884,106323242,167236328⟩, ⟨1820312500,2031250000,1847656250,1953125000,1916290283,1990661621,1994628906,2056152343,2036560058,1858825683,1742553710⟩))
      (BinTree.of8
        (⟨0,0,0,0,-67382813,-1922608,-52368165,16235351,-316619874,155853271,204650878⟩, ⟨1812500000,2070312500,1859375000,1988281250,1936294555,1961883544,1947631835,2016235351,2064514160,1848632812,1690887451⟩)
        (⟨0,0,0,0,-67382813,17791748,-28213501,29190063,-267284394,118541717,167701721⟩, ⟨1835937500,2046875000,1871093750,1976562500,1936874389,1979278564,1971786499,2029190063,2046207427,1869258880,1745479583⟩)
        lrZ
        (⟨0,0,0,0,-44921875,-31051637,-70968628,-6668091,-303249360,165668487,202568054⟩, ⟨1828125000,2085937500,1882812500,2011718750,1957008361,1954391479,1929031372,1993331909,2074153900,1859348297,1696094512⟩)
        (⟨0,0,0,0,-44921875,-13153077,-48828125,4882812,-253845216,129852294,165527343⟩, ⟨1851562500,2062500000,1894531250,2000000000,1957534790,1970184326,1951171875,2004882812,2055816650,1879791259,1749145507⟩)
        lrZ
        (⟨0,0,0,0,-22460938,-41503907,-67214966,-16769410,-239688874,140300750,165107727⟩, ⟨1867187500,2078125000,1917968750,2023437500,1978271483,1963378906,1932785034,1983230590,2065631866,1890003204,1749240874⟩)
        (⟨0,0,0,0,-89843750,70266723,18569946,67855834,-239093781,67855834,126670837⟩, ⟨1843750000,2007812500,1859375000,1941406250,1916847229,2007369995,2018569946,2067855834,2017772674,1879535675,1797946929⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,86608886,40283203,73974609,-191955567,28259277,85327148⟩, ⟨1867187500,1984375000,1871093750,1929687500,1917327880,2021789550,2040283203,2073974609,1998901367,1900146484,1852600097⟩)
        (⟨0,0,0,0,-67382813,34912109,-6286622,39489746,-221389772,80520629,127532958⟩, ⟨1859375000,2023437500,1882812500,1964843750,1937377929,1994384765,1993713378,2039489746,2027694702,1889785766,1799331665⟩)
        (⟨0,0,0,0,-67382813,49438476,13412475,47134399,-175518036,41656493,85487365⟩, ⟨1882812500,2000000000,1894531250,1953125000,1937805175,2007202148,2013412475,2047134399,2008731842,1910213470,1852443694⟩)
        (⟨0,0,0,0,-89843750,95169066,56838989,76461791,-144840241,-12358786,41900634⟩, ⟨1890625000,1960937500,1882812500,1917968750,1917579650,2029342651,2056838989,2076461791,1979858398,1920658111,1906513213⟩)
        (⟨0,0,0,0,-89843750,100097655,67626953,74837023,-98876954,-54504395,-4394532⟩, ⟨1914062500,1937500000,1894531250,1906250000,1917724609,2033691406,2067626953,2074951171,1960449218,1940734863,1957031250⟩)
        (⟨0,0,0,0,-67382813,61370849,30883789,50659179,-129669190,1434326,42663574⟩, ⟨1906250000,1976562500,1906250000,1941406250,1938156127,2017730712,2030883789,2050659179,1989685058,1930541992,1904815673⟩)
        (⟨0,0,0,0,-67382813,66818237,43334960,49926757,-83957673,-40180207,-2475960⟩, ⟨1929687500,1953125000,1917968750,1929687500,1938316344,2022537231,2043334960,2049926757,1970428466,1950702667,1955921172⟩)
        (⟨0,0,0,0,-44921875,2151488,-28915406,13778686,-205638886,92838286,126731872⟩, ⟨1875000000,2039062500,1906250000,1988281250,1957984924,1983688354,1971084594,2013778686,2037273406,1900135040,1801456450⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,14862060,-11230469,20019531,-159057618,54199218,86181640⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958358764,1994903564,1988769531,2020019531,2018524169,1920379638,1853027343⟩)
        (⟨0,0,0,0,-22460938,-28015137,-49316407,-9277344,-191894532,103698730,126220703⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978668212,1975280761,1950683593,1990722656,2047058105,1910461425,1802795410⟩)
        (⟨0,0,0,0,-22460938,-17120362,-33645630,-4440308,-145298005,65898894,85578918⟩, ⟨1914062500,2031250000,1941406250,2000000000,1978988646,1984893798,1966354370,1995559692,2028278350,1930644989,1854351043⟩)
        (⟨0,0,0,0,-44921875,-12451172,-24230958,-10925293,-114486695,-27847291,-4364014⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958618164,1989013671,1975769042,1989074707,1979934692,1940475463,1900558471⟩)
        (⟨0,0,0,0,-89843750,100097655,74837023,67626953,-54504395,-98876954,-53222657⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917724609,2033691406,2074951171,2067626953,1940734863,1960449218,2004638671⟩)
        (⟨0,0,0,0,-89843750,95169066,76461791,56838989,-12358786,-144840241,-104972840⟩, ⟨1960937500,1890625000,1917968750,1882812500,1917579650,2029342651,2076461791,2056838989,1920658111,1979858398,2049758911⟩)
        (⟨0,0,0,0,-67382813,66818237,49926757,43334960,-40180207,-83957673,-51200867⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938316344,2022537231,2049926757,2043334960,1950702667,1970428466,2003524780⟩)
        (⟨0,0,0,0,-67382813,61370849,50659179,30883789,1434326,-129669190,-103454590⟩, ⟨1976562500,1906250000,1941406250,1906250000,1938156127,2017730712,2050659179,2030883789,1930541992,1989685058,2047454833⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,86608886,73974609,40283203,28259277,-191955567,-160034180⟩, ⟨1984375000,1867187500,1929687500,1871093750,1917327880,2021789550,2073974609,2040283203,1900146484,1998901367,2091979979⟩)
        (⟨0,0,0,0,-89843750,70266723,67855834,18569946,67855834,-239093781,-215782166⟩, ⟨2007812500,1843750000,1941406250,1859375000,1916847229,2007369995,2067855834,2018569946,1879535675,2017772674,2132472991⟩)
        (⟨0,0,0,0,-67382813,49438476,47134399,13412475,41656493,-175518036,-156898499⟩, ⟨2000000000,1882812500,1953125000,1894531250,1937805175,2007202148,2047134399,2013412475,1910213470,2008731842,2089389801⟩)
        (⟨0,0,0,0,-67382813,34912109,39489746,-6286622,80520629,-221389772,-211029053⟩, ⟨2023437500,1859375000,1964843750,1882812500,1937377929,1994384765,2039489746,1993713378,1889785766,2027694702,2130599975⟩)
        (⟨0,0,0,0,-44921875,-12451172,-10925293,-24230958,-27847291,-114486695,-101593018⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958618164,1989013671,1989074707,1975769042,1940475463,1979934692,1995681762⟩)
        (⟨0,0,0,0,-44921875,14862060,20019531,-11230469,54199218,-159057618,-153076172⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958358764,1994903564,2020019531,1988769531,1920379638,2018524169,2086914062⟩)
        (⟨0,0,0,0,-44921875,2151488,13778686,-28915406,92838286,-205638886,-205589295⟩, ⟨2039062500,1875000000,1988281250,1906250000,1957984924,1983688354,2013778686,1971084594,1900135040,2037273406,2126522064⟩)
        (⟨0,0,0,0,-22460938,-17120362,-4440308,-33645630,65898894,-145298005,-148567200⟩, ⟨2031250000,1914062500,2000000000,1941406250,1978988646,1984893798,1995559692,1966354370,1930644989,2028278350,2083637237⟩))
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-28015137,-9277344,-49316407,103698730,-191894532,-201538086⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978668212,1975280761,1990722656,1950683593,1910461425,2047058105,2123413085⟩)
        (⟨0,0,0,0,-89843750,51330565,56152343,-5371094,106323242,-286254884,-272216797⟩, ⟨2031250000,1820312500,1953125000,1847656250,1916290283,1990661621,2056152343,1994628906,1858825683,2036560058,2172241210⟩)
        (⟨0,0,0,0,-89843750,29800414,41793823,-31539917,143375396,-333438874,-329338074⟩, ⟨2054687500,1796875000,1964843750,1835937500,1915657043,1971664428,2041793823,1968460083,1838016510,2055080413,2211284637⟩)
        (⟨0,0,0,0,-67382813,17791748,29190063,-28213501,118541717,-267284394,-265846253⟩, ⟨2046875000,1835937500,1976562500,1871093750,1936874389,1979278564,2029190063,1971786499,1869258880,2046207427,2169071197⟩)
        (⟨0,0,0,0,-67382813,-1922608,16235351,-52368165,155853271,-316619874,-321350098⟩, ⟨2070312500,1812500000,1988281250,1859375000,1936294555,1961883544,2016235351,1947631835,1848632812,2064514160,2205108642⟩)
        (⟨0,0,0,0,-89843750,5676269,24780273,-59936524,179718017,-380645753,-387145997⟩, ⟨2078125000,1773437500,1976562500,1824218750,1914947509,1950378417,2024780273,1940063476,1817108154,2073150634,2245452880⟩)
        lrZ
        (⟨0,0,0,0,-67382813,-24230958,625610,-78750611,191860198,-367633820,-377540589⟩, ⟨2093750000,1789062500,2000000000,1847656250,1935638427,1942199707,2000625610,1921249389,1827907562,2082614898,2239444732⟩)))))
      (.node (.node (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-44921875,-13153077,4882812,-48828125,129852294,-253845216,-258789063⟩, ⟨2062500000,1851562500,2000000000,1894531250,1957534790,1970184326,2004882812,1951171875,1879791259,2055816650,2164428710⟩)
        (⟨0,0,0,0,-44921875,-31051637,-6668091,-70968628,165668487,-303249360,-312675477⟩, ⟨2085937500,1828125000,2011718750,1882812500,1957008361,1954391479,1993331909,1929031372,1859348297,2074153900,2200634002⟩)
        (⟨0,0,0,0,-22460938,-41503907,-16769410,-67214966,140300750,-239688874,-256309510⟩, ⟨2078125000,1867187500,2023437500,1917968750,1978271483,1963378906,1983230590,1932785034,1890003204,2065631866,2161487579⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,0,-107543946,-110595704,-76904297,-177551270,71105957,75317382⟩, ⟨1906250000,2046875000,1953125000,2023437500,1998962402,1941528320,1889404296,1923095703,2036804199,1919982910,1795593261⟩)
        (⟨0,0,0,0,0,-84716797,-77331543,-67199708,-86441041,-5111695,-7843018⟩, ⟨1953125000,2000000000,1976562500,2000000000,1999633789,1961669921,1922668457,1932800292,1999069213,1960403442,1898025512⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,0,-84716797,-67199708,-77331543,-5111695,-86441041,-98114014⟩, ⟨2000000000,1953125000,2000000000,1976562500,1999633789,1961669921,1932800292,1922668457,1960403442,1999069213,1986495971⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,0,-107543946,-76904297,-110595704,71105957,-177551270,-202270508⟩, ⟨2046875000,1906250000,2023437500,1953125000,1998962402,1941528320,1923095703,1889404296,1919982910,2036804199,2067687988⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))
      lrZ32)))

private theorem check_hull_2 : allPow2 8 0 (fun i => !(2 < killRound i) || boxInHull (boxAt i) hull_2) = true := by decide

private theorem check_lr_2_0 : allPow2 6 0 (fun i => !(2 < killRound i) || btGet lrZ lrTbl_2 8 i == computeLR (boxAt i) hull_2) = true := by decide

private theorem check_lr_2_1 : allPow2 6 64 (fun i => !(2 < killRound i) || btGet lrZ lrTbl_2 8 i == computeLR (boxAt i) hull_2) = true := by decide

private theorem check_lr_2_2 : allPow2 6 128 (fun i => !(2 < killRound i) || btGet lrZ lrTbl_2 8 i == computeLR (boxAt i) hull_2) = true := by decide

private theorem check_lr_2_3 : allPow2 6 192 (fun i => !(2 < killRound i) || btGet lrZ lrTbl_2 8 i == computeLR (boxAt i) hull_2) = true := by decide

private theorem check_lr_2 : allPow2 8 0 (fun i => !(2 < killRound i) || btGet lrZ lrTbl_2 8 i == computeLR (boxAt i) hull_2) = true :=
  allPow2_8_of_6 check_lr_2_0 check_lr_2_1 check_lr_2_2 check_lr_2_3

private theorem check_kills_2 : allPow2 8 0 (fun i => !(killRound i == 3) || checkKilledAt 2 hull_2 lrTbl_2 i) = true := by decide

def hull_3 : List Pt32 := [(-18, -14), (-12, -14), (-2, -12), (4, -8), (4, 8), (-2, 12), (-12, 14), (-18, 14)]

def lrTbl_3 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node (.node (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,186340332,67642211,166748046,-483562470,113342284,241333007⟩, ⟨1695312500,2000000000,1707031250,1859375000,1812408446,2018737792,2067642211,2166748046,2024467468,1764965057,1614017486⟩)
        lrZ))
      (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-202148438,208648681,98937988,176574707,-431137086,74820251,200622558⟩, ⟨1718750000,1976562500,1718750000,1847656250,1813064574,2038421630,2098937988,2176574707,2005645751,1786621093,1677185058⟩)
        (⟨0,0,0,0,-202148438,224082946,123352050,183593750,-378673554,34791410,159851074⟩, ⟨1742187500,1953125000,1730468750,1835937500,1813518523,2052040100,2123352050,2183593750,1986801147,1808193206,1739734649⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,140380859,185791015,-326171876,-5594402,116608192⟩, ⟨1765625000,1929687500,1742187500,1824218750,1813781737,2059936523,2140380859,2185791015,1967956542,1829315185,1800292968⟩))
      lrZ8))
      (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,185791015,140380859,-5594402,-326171876,-229980469⟩, ⟨1929687500,1765625000,1824218750,1742187500,1813781737,2059936523,2185791015,2140380859,1829315185,1967956542,2139343261⟩)
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,224082946,183593750,123352050,34791410,-378673554,-292716980⟩, ⟨1953125000,1742187500,1835937500,1730468750,1813518523,2052040100,2183593750,2123352050,1808193206,1986801147,2179473876⟩)
        (⟨0,0,0,0,-202148438,208648681,176574707,98937988,74820251,-431137086,-356567383⟩, ⟨1976562500,1718750000,1847656250,1718750000,1813064574,2038421630,2176574707,2098937988,1786621093,2005645751,2219573974⟩)
        lrZ)
      (BinTree.of8
        lrZ
        (⟨0,0,0,0,-202148438,186340332,166748046,67642211,113342284,-483562470,-420982361⟩, ⟨2000000000,1695312500,1859375000,1707031250,1812408446,2018737792,2166748046,2067642211,1764965057,2024467468,2259643554⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ))))
      (.node (.node (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,151245116,39306640,141113281,-462265016,127319335,244506835⟩, ⟨1710937500,2015625000,1730468750,1882812500,1832946777,2005981445,2039306640,2141113281,2034362792,1775329589,1616760253⟩))
      (BinTree.of8
        lrZ
        (⟨0,0,0,0,-157226563,112648010,12954711,113265991,-441005707,141510009,245330810⟩, ⟨1726562500,2031250000,1753906250,1906250000,1853382110,1990135192,2012954711,2113265991,2044319152,1785778045,1620121001⟩)
        (⟨0,0,0,0,-179687500,175888061,73562622,154632568,-411022187,90011596,204010009⟩, ⟨1734375000,1992187500,1742187500,1871093750,1833671569,2027725219,2073562622,2154632568,2015869140,1796810150,1678455352⟩)
        (⟨0,0,0,0,-179687500,193786620,101440429,162597656,-359741212,50520987,162597656⟩, ⟨1757812500,1968750000,1753906250,1859375000,1834197998,2043518066,2101440429,2162597656,1996948242,1818206787,1739532470⟩)
        (⟨0,0,0,0,-157226563,140533447,45593261,129272460,-390945436,103790283,206817626⟩, ⟨1750000000,2007812500,1765625000,1894531250,1854202270,2014739990,2045593261,2129272460,2025772094,1807083129,1680343627⟩)
        (⟨0,0,0,0,-157226563,161804199,75424194,139648437,-340847016,65856933,165405273⟩, ⟨1773437500,1984375000,1777343750,1882812500,1854827880,2033508300,2075424194,2139648437,2007095336,1828304290,1739948272⟩)
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,102455138,19241333,101119995,-370906830,117782592,207565307⟩, ⟨1765625000,2023437500,1789062500,1917968750,1874652862,1999351501,2019241333,2101119995,2035705566,1817440032,1682849883⟩)
        (⟨0,0,0,0,-134765625,126190185,47912597,114379882,-321990968,79437255,167816162⟩, ⟨1789062500,2000000000,1800781250,1906250000,1875350952,2020294189,2047912597,2114379882,2017013549,1838485717,1740982055⟩)
        (⟨0,0,0,0,-112304688,66711425,-5126954,71533203,-350906373,131988525,208892822⟩, ⟨1781250000,2039062500,1812500000,1941406250,1895172118,1986022949,1994873046,2071533203,2045547485,1827880859,1685974121⟩)
        (⟨0,0,0,0,-112304688,88630676,21560668,86105346,-303173066,93231200,168487548⟩, ⟨1804687500,2015625000,1824218750,1929687500,1895816802,2005363464,2021560668,2086105346,2026924133,1848751068,1742633819⟩)
        (⟨0,0,0,0,-179687500,205459594,121124267,165710449,-308422089,10135173,120817323⟩, ⟨1781250000,1945312500,1765625000,1847656250,1834541320,2053817749,2121124267,2165710449,1978027343,1839496612,1799991607⟩)
        (⟨0,0,0,0,-179687500,212463378,133544921,167236328,-257064820,-30607611,75675495⟩, ⟨1804687500,1921875000,1777343750,1835937500,1834747314,2059997558,2133544921,2167236328,1959106445,1859985351,1854888916⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,175811767,99365234,145263671,-290710450,25507778,123291015⟩, ⟨1796875000,1960937500,1789062500,1871093750,1855239867,2045867919,2099365234,2145263671,1988098144,1849441528,1798934936⟩)
        (⟨0,0,0,0,-157226563,183334350,113525390,145751953,-240535737,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855461120,2052505493,2113525390,2145751953,1969100952,1870277404,1856536864⟩)
        (⟨0,0,0,0,-179687500,219985961,145812988,168488718,-207408906,-73455812,30038475⟩, ⟨1828125000,1898437500,1789062500,1824218750,1834968566,2066635131,2145812988,2169128417,1939804077,1880157470,1906753539⟩)
        (⟨0,0,0,0,-179687500,223928832,158039538,163898913,-161315919,-116210938,-17578125⟩, ⟨1851562500,1875000000,1800781250,1812500000,1835205078,2073730468,2158691406,2171386718,1919921875,1900024414,1955200195⟩)
        (⟨0,0,0,0,-157226563,189819335,124877929,146606445,-191192628,-57403565,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855651854,2058227539,2124877929,2146606445,1949981689,1890457153,1907608032⟩)
        (⟨0,0,0,0,-157226563,194488525,136840820,142903010,-144851685,-100082398,-13458252⟩, ⟨1867187500,1890625000,1824218750,1835937500,1855857848,2064407348,2136840820,2147827148,1930145263,1910293579,1956512450⟩)
        (⟨0,0,0,0,-134765625,144088744,73501586,121795654,-273036957,40523409,125518798⟩, ⟨1812500000,1976562500,1812500000,1894531250,1875877380,2036087036,2073501586,2121795654,1998168945,1859447479,1798496245⟩)
        (⟨0,0,0,0,-134765625,153686522,92712402,123901367,-224044801,-219375,82608182⟩, ⟨1835937500,1953125000,1824218750,1882812500,1876159667,2044555664,2092712402,2123901367,1979095458,1880325317,1855392456⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,108215332,46264648,96435546,-255401612,54260253,127502441⟩, ⟨1828125000,1992187500,1835937500,1917968750,1896392821,2022644042,2046264648,2096435546,2008087158,1869537353,1798675537⟩)
        (⟨0,0,0,0,-112304688,122093200,67794799,101074218,-207592011,14439284,84350585⟩, ⟨1851562500,1968750000,1847656250,1906250000,1896800994,2034889221,2067794799,2101074218,1989089965,1890239715,1854099273⟩)
        (⟨0,0,0,0,-134765625,159133910,103332519,123718261,-175197602,-41809083,36971161⟩, ⟨1859375000,1929687500,1835937500,1871093750,1876319885,2049362182,2103332519,2123718261,1960021972,1900619506,1908164977⟩)
        (⟨0,0,0,0,-134765625,164155883,114379882,121060727,-128829957,-84411622,-9887696⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876495361,2054626464,2114379882,2123901367,1940307617,1920501708,1957305908⟩)
        (⟨0,0,0,0,-112304688,127929687,81176757,100463867,-159744264,-26672364,39694717⟩, ⟨1875000000,1945312500,1859375000,1894531250,1896972655,2040039062,2081176757,2100463867,1969940185,1910751342,1908432006⟩)
        (⟨0,0,0,0,-112304688,132858276,91308593,98372065,-113250733,-69198609,-6866456⟩, ⟨1898437500,1921875000,1871093750,1882812500,1897117614,2044387817,2091308593,2099609375,1950408935,1930648803,1957580565⟩)
        (⟨0,0,0,0,-179687500,223928832,163898913,158039538,-116210938,-161315919,-67138672⟩, ⟨1875000000,1851562500,1812500000,1800781250,1835205078,2073730468,2171386718,2158691406,1900024414,1919921875,2003906249⟩)
        (⟨0,0,0,0,-179687500,219985961,168488718,145812988,-73455812,-207408906,-117263794⟩, ⟨1898437500,1828125000,1824218750,1789062500,1834968566,2066635131,2169128417,2145812988,1880157470,1939804077,2052520751⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,136840820,-100082398,-144851685,-62683106⟩, ⟨1890625000,1867187500,1835937500,1824218750,1855857848,2064407348,2147827148,2136840820,1910293579,1930145263,2004867553⟩)
        (⟨0,0,0,0,-157226563,189819335,146606445,124877929,-57403565,-191192628,-113128663⟩, ⟨1914062500,1843750000,1847656250,1812500000,1855651854,2058227539,2146606445,2124877929,1890457153,1949981689,2053131103⟩)
        (⟨0,0,0,0,-179687500,212463378,167236328,133544921,-30607611,-257064820,-170104981⟩, ⟨1921875000,1804687500,1835937500,1777343750,1834747314,2059997558,2167236328,2133544921,1859985351,1959106445,2097900390⟩)
        (⟨0,0,0,0,-179687500,205459594,165710449,121124267,10135173,-308422089,-227500916⟩, ⟨1945312500,1781250000,1847656250,1765625000,1834541320,2053817749,2165710449,2121124267,1839496612,1978027343,2138687133⟩)
        (⟨0,0,0,0,-157226563,183334350,145751953,113525390,-15235007,-240535737,-165504456⟩, ⟨1937500000,1820312500,1859375000,1800781250,1855461120,2052505493,2145751953,2113525390,1870277404,1969100952,2096649169⟩)
        (⟨0,0,0,0,-157226563,175811767,145263671,99365234,25507778,-290710450,-225006104⟩, ⟨1960937500,1796875000,1871093750,1789062500,1855239867,2045867919,2145263671,2099365234,1849441528,1988098144,2138061522⟩)
        (⟨0,0,0,0,-134765625,164155883,121060727,114379882,-84411622,-128829957,-58776856⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876495361,2054626464,2123901367,2114379882,1920501708,1940307617,2005310058⟩)
        (⟨0,0,0,0,-134765625,159133910,123718261,103332519,-41809083,-175197602,-109329224⟩, ⟨1929687500,1859375000,1871093750,1835937500,1876319885,2049362182,2123718261,2103332519,1900619506,1960021972,2053222656⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132858276,98372065,91308593,-69198609,-113250733,-55419922⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897117614,2044387817,2099609375,2091308593,1930648803,1950408935,2005233764⟩)
        (⟨0,0,0,0,-112304688,127929687,100463867,81176757,-26672364,-159744264,-105865479⟩, ⟨1945312500,1875000000,1894531250,1859375000,1896972655,2040039062,2100463867,2081176757,1910751342,1969940185,2051544188⟩)
        (⟨0,0,0,0,-134765625,153686522,123901367,92712402,-219375,-224044801,-163848877⟩, ⟨1953125000,1835937500,1882812500,1824218750,1876159667,2044555664,2123901367,2092712402,1880325317,1979095458,2095428466⟩)
        (⟨0,0,0,0,-134765625,144088744,121795654,73501586,40523409,-273036957,-221946717⟩, ⟨1976562500,1812500000,1894531250,1812500000,1875877380,2036087036,2121795654,2073501586,1859447479,1998168945,2137466430⟩)
        (⟨0,0,0,0,-112304688,122093200,101074218,67794799,14439284,-207592011,-161766053⟩, ⟨1968750000,1851562500,1906250000,1847656250,1896800994,2034889221,2101074218,2067794799,1890239715,1989089965,2094238281⟩)
        (⟨0,0,0,0,-112304688,108215332,96435546,46264648,54260253,-255401612,-218322754⟩, ⟨1992187500,1828125000,1917968750,1835937500,1896392821,2022644042,2096435546,2046264648,1869537353,2008087158,2136138915⟩)
        (⟨0,0,0,0,-179687500,193786620,162597656,101440429,50520987,-359741212,-289245606⟩, ⟨1968750000,1757812500,1859375000,1753906250,1834197998,2043518066,2162597656,2101440429,1818206787,1996948242,2179443358⟩)
        (⟨0,0,0,0,-179687500,175888061,154632568,73562622,90011596,-411022187,-351554871⟩, ⟨1992187500,1734375000,1871093750,1742187500,1833671569,2027725219,2154632568,2073562622,1796810150,2015869140,2220169067⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,161804199,139648437,75424194,65856933,-340847016,-285209656⟩, ⟨1984375000,1773437500,1882812500,1777343750,1854827880,2033508300,2139648437,2075424194,1828304290,2007095336,2179443359⟩)
        (⟨0,0,0,0,-157226563,140533447,129272460,45593261,103790283,-390945436,-345977784⟩, ⟨2007812500,1750000000,1894531250,1765625000,1854202270,2014739990,2129272460,2045593261,1807083129,2025772094,2219192504⟩)
        (⟨0,0,0,0,-179687500,151245116,141113281,39306640,127319335,-462265016,-414428711⟩, ⟨2015625000,1710937500,1882812500,1730468750,1832946777,2005981445,2141113281,2039306640,1775329589,2034362792,2258728026⟩)
        lrZ
        (⟨0,0,0,0,-157226563,112648010,113265991,12954711,141510009,-441005707,-407310486⟩, ⟨2031250000,1726562500,1906250000,1753906250,1853382110,1990135192,2113265991,2012954711,1785778045,2044319152,2256973266⟩)
        lrZ
        (⟨0,0,0,0,-134765625,126190185,114379882,47912597,79437255,-321990968,-280609131⟩, ⟨2000000000,1789062500,1906250000,1800781250,1875350952,2020294189,2114379882,2047912597,1838485717,2017013549,2178329467⟩)
        (⟨0,0,0,0,-134765625,102455138,101119995,19241333,117782592,-370906830,-339836121⟩, ⟨2023437500,1765625000,1917968750,1789062500,1874652862,1999351501,2101119995,2019241333,1817440032,2035705566,2217308044⟩))))))
      (.node (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,88630676,86105346,21560668,93231200,-303173066,-275444031⟩, ⟨2015625000,1804687500,1929687500,1824218750,1895816802,2005363464,2086105346,2021560668,1848751068,2026924133,2176315307⟩)
        (⟨0,0,0,0,-112304688,66711425,71533203,-5126954,131988525,-350906373,-333129883⟩, ⟨2039062500,1781250000,1941406250,1812500000,1895172118,1986022949,2071533203,1994873046,1827880859,2045547485,2215805053⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8)
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-89843750,33302306,-27511597,44357299,-330944062,144783019,207756042⟩, ⟨1796875000,2054687500,1835937500,1964843750,1915760040,1974754333,1972488403,2044357299,2055103302,1838405609,1689716338⟩)
        (⟨0,0,0,0,-89843750,53405761,-2807618,57495117,-284393312,107025146,169433593⟩, ⟨1820312500,2031250000,1847656250,1953125000,1916351318,1992492675,1997192382,2057495117,2036682128,1859100341,1744903564⟩))
      (BinTree.of8
        (⟨0,0,0,0,-67382813,2227783,-47912598,19592285,-314132691,156967163,205230712⟩, ⟨1812500000,2070312500,1859375000,1988281250,1936416625,1965545654,1952087402,2019592285,2064620971,1849014282,1694076538⟩)
        (⟨0,0,0,0,-67382813,20515441,-25192261,31295776,-265651703,119720458,167839050⟩, ⟨1835937500,2046875000,1871093750,1976562500,1936954497,1981681823,1974807739,2031295776,2046253204,1869533538,1747791289⟩)
        lrZ
        (⟨0,0,0,0,-44921875,-26512147,-66329957,-2761841,-301174164,166316985,203788757⟩, ⟨1828125000,2085937500,1882812500,2011718750,1957141876,1958396911,1933670043,1997238159,2074329376,1859706878,1699054717⟩)
        (⟨0,0,0,0,-44921875,-10040284,-45593262,7507324,-252273561,130249023,166229248⟩, ⟨1851562500,2062500000,1894531250,2000000000,1957626342,1972930908,1954406738,2007507324,2055923461,1880050659,1751296997⟩)
        lrZ
        (⟨0,0,0,0,-22460938,-38261414,-64010621,-13870240,-238506318,141063689,166252136⟩, ⟨1867187500,2078125000,1917968750,2023437500,1978366851,1966239929,1935989379,1986129760,2065784454,1890193939,1750766753⟩)
        (⟨0,0,0,0,-89843750,71174621,19912719,68222045,-237804413,67855834,128097534⟩, ⟨1843750000,2007812500,1859375000,1941406250,1916873931,2008171081,2019912719,2068222045,2017974853,1879711151,1799472808⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,86608886,40649414,75439453,-191177369,28259277,85876464⟩, ⟨1867187500,1984375000,1871093750,1929687500,1917327880,2021789550,2040649414,2075439453,1998992919,1900238037,1853424072⟩)
        (⟨0,0,0,0,-67382813,36468505,-4455567,40588378,-220245362,81115722,128265380⟩, ⟨1859375000,2023437500,1882812500,1964843750,1937423705,1995758056,1995544433,2040588378,2027694702,1889968872,1800888061⟩)
        (⟨0,0,0,0,-67382813,50086975,14297485,47470092,-174800873,41656493,86395263⟩, ⟨1882812500,2000000000,1894531250,1953125000,1937824248,2007774353,2014297485,2047470092,2008853912,1910320281,1853366851⟩)
        (⟨0,0,0,0,-89843750,96206664,58303833,76843261,-144512177,-12358786,41900634⟩, ⟨1890625000,1960937500,1882812500,1917968750,1917610168,2030258178,2058303833,2076843261,1979858398,1920680999,1906757354⟩)
        (⟨0,0,0,0,-89843750,100097655,67626953,74837023,-98266603,-54443360,-4394532⟩, ⟨1914062500,1937500000,1894531250,1906250000,1917724609,2033691406,2067626953,2074951171,1960449218,1940734863,1957336425⟩)
        (⟨0,0,0,0,-67382813,61370849,31066894,51391601,-129318238,1434326,42938232⟩, ⟨1906250000,1976562500,1906250000,1941406250,1938156127,2017730712,2031066894,2051391601,1989730834,1930587768,1905227661⟩)
        (⟨0,0,0,0,-67382813,66818237,43334960,49926757,-83866120,-40145875,-2475960⟩, ⟨1929687500,1953125000,1917968750,1929687500,1938316344,2022537231,2043334960,2049926757,1970428466,1950736999,1956253051⟩)
        (⟨0,0,0,0,-44921875,4096984,-26840210,15365600,-204509736,93044280,127037048⟩, ⟨1875000000,2039062500,1906250000,1988281250,1958042144,1985404968,1973159790,2015365600,2037326812,1900310516,1802921294⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,15899657,-10070801,20812988,-158462525,54641723,86212158⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958389282,1995819091,1989929199,2020812988,2018539428,1920486450,1853927612⟩)
        (⟨0,0,0,0,-22460938,-25939942,-47241211,-7446290,-191070558,104187011,126892089⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978729247,1977111816,1952758789,1992553710,2047149658,1910583496,1803771972⟩)
        (⟨0,0,0,0,-22460938,-15953064,-32455445,-3433228,-144771576,66173552,85899353⟩, ⟨1914062500,2031250000,1941406250,2000000000,1979022979,1985923767,1967544555,1996566772,2028324127,1930736541,1855106353⟩)
        (⟨0,0,0,0,-44921875,-11932374,-23620606,-10559083,-114181519,-27664185,-4119874⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958633422,1989471435,1976379394,1989440917,1979934692,1940536499,1901077270⟩)
        (⟨0,0,0,0,-89843750,100097655,74837023,67626953,-54443360,-98266603,-52795411⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917724609,2033691406,2074951171,2067626953,1940734863,1960449218,2004638671⟩)
        (⟨0,0,0,0,-89843750,96206664,76843261,58303833,-12358786,-144512177,-104667664⟩, ⟨1960937500,1890625000,1917968750,1882812500,1917610168,2030258178,2076843261,2058303833,1920680999,1979858398,2049758911⟩)
        (⟨0,0,0,0,-67382813,66818237,49926757,43334960,-40145875,-83866120,-50811768⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938316344,2022537231,2049926757,2043334960,1950736999,1970428466,2003524780⟩)
        (⟨0,0,0,0,-67382813,61370849,51391601,31066894,1434326,-129318238,-102996827⟩, ⟨1976562500,1906250000,1941406250,1906250000,1938156127,2017730712,2051391601,2031066894,1930587768,1989730834,2047775268⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,86608886,75439453,40649414,28259277,-191177369,-159118653⟩, ⟨1984375000,1867187500,1929687500,1871093750,1917327880,2021789550,2075439453,2040649414,1900238037,1998992919,2092620849⟩)
        (⟨0,0,0,0,-89843750,71174621,68222045,19912719,67855834,-237804413,-214134217⟩, ⟨2007812500,1843750000,1941406250,1859375000,1916873931,2008171081,2068222045,2019912719,1879711151,2017974853,2133995056⟩)
        (⟨0,0,0,0,-67382813,50086975,47470092,14297485,41656493,-174800873,-155906678⟩, ⟨2000000000,1882812500,1953125000,1894531250,1937824248,2007774353,2047470092,2014297485,1910320281,2008853912,2090347290⟩)
        (⟨0,0,0,0,-67382813,36468505,40588378,-4455567,81115722,-220245362,-209381104⟩, ⟨2023437500,1859375000,1964843750,1882812500,1937423705,1995758056,2040588378,1995544433,1889968872,2027694702,2130966186⟩)
        (⟨0,0,0,0,-44921875,-11932374,-10559083,-23620606,-27664185,-114181519,-101043702⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958633422,1989471435,1989440917,1976379394,1940536499,1979934692,1995803833⟩)
        (⟨0,0,0,0,-44921875,15899657,20812988,-10070801,54641723,-158462525,-152130127⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958389282,1995819091,2020812988,1989929199,1920486450,2018539428,2086990355⟩)
        (⟨0,0,0,0,-44921875,4096984,15365600,-26840210,93044280,-204509736,-204063416⟩, ⟨2039062500,1875000000,1988281250,1906250000,1958042144,1985404968,2015365600,1973159790,1900310516,2037326812,2126888275⟩)
        (⟨0,0,0,0,-22460938,-15953064,-3433228,-32455445,66173552,-144771576,-147972107⟩, ⟨2031250000,1914062500,2000000000,1941406250,1979022979,1985923767,1996566772,1967544555,1930736541,2028324127,2083980560⟩))
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-25939942,-7446290,-47241211,104187011,-191070558,-200561524⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978729247,1977111816,1992553710,1952758789,1910583496,2047149658,2124114989⟩)
        (⟨0,0,0,0,-89843750,53405761,57495117,-2807618,107025146,-284393312,-269714356⟩, ⟨2031250000,1820312500,1953125000,1847656250,1916351318,1992492675,2057495117,1997192382,1859100341,2036682128,2173828124⟩)
        (⟨0,0,0,0,-89843750,33302306,44357299,-27511597,144783019,-330944062,-325859070⟩, ⟨2054687500,1796875000,1964843750,1835937500,1915760040,1974754333,2044357299,1972488403,1838405609,2055103302,2211284637⟩)
        (⟨0,0,0,0,-67382813,20515441,31295776,-25192261,119720458,-265651703,-263420105⟩, ⟨2046875000,1835937500,1976562500,1871093750,1936954497,1981681823,2031295776,1974807739,1869533538,2046253204,2169322967⟩)
        (⟨0,0,0,0,-67382813,2227783,19592285,-47912598,156967163,-314132691,-318023682⟩, ⟨2070312500,1812500000,1988281250,1859375000,1936416625,1965545654,2019592285,1952087402,1849014282,2064620971,2205825805⟩)
        lrZ
        lrZ
        lrZ))))
      (.node (.node (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-44921875,-10040284,7507324,-45593262,130249023,-252273561,-256561280⟩, ⟨2062500000,1851562500,2000000000,1894531250,1957626342,1972930908,2007507324,1954406738,1880050659,2055923461,2165206908⟩)
        (⟨0,0,0,0,-44921875,-26512147,-2761841,-66329957,166316985,-301174164,-309623719⟩, ⟨2085937500,1828125000,2011718750,1882812500,1957141876,1958396911,1997238159,1933670043,1859706878,2074329376,2201946258⟩)
        (⟨0,0,0,0,-22460938,-38261414,-13870240,-64010621,141063689,-238506318,-254783631⟩, ⟨2078125000,1867187500,2023437500,1917968750,1978366851,1966239929,1986129760,1935989379,1890193939,2065784454,2162670135⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,0,-105468750,-108886719,-74707032,-177062989,72265625,76904296⟩, ⟨1906250000,2046875000,1953125000,2023437500,1999023437,1943359375,1891113281,1925292968,2036987304,1920043945,1796020507⟩)
        (⟨0,0,0,0,0,-84197999,-76965333,-66589356,-86257935,-4806519,-7293702⟩, ⟨1953125000,2000000000,1976562500,2000000000,1999649047,1962127685,1923034667,1933410644,1999130249,1960403442,1898147583⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,0,-84197999,-66589356,-76965333,-4806519,-86257935,-97869874⟩, ⟨2000000000,1953125000,2000000000,1976562500,1999649047,1962127685,1933410644,1923034667,1960403442,1999130249,1987014770⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,0,-105468750,-74707032,-108886719,72265625,-177062989,-201904297⟩, ⟨2046875000,1906250000,2023437500,1953125000,1999023437,1943359375,1925292968,1891113281,1920043945,2036987304,2069213867⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))
      lrZ32)))

private theorem check_hull_3 : allPow2 8 0 (fun i => !(3 < killRound i) || boxInHull (boxAt i) hull_3) = true := by decide

private theorem check_lr_3_0 : allPow2 6 0 (fun i => !(3 < killRound i) || btGet lrZ lrTbl_3 8 i == computeLR (boxAt i) hull_3) = true := by decide

private theorem check_lr_3_1 : allPow2 6 64 (fun i => !(3 < killRound i) || btGet lrZ lrTbl_3 8 i == computeLR (boxAt i) hull_3) = true := by decide

private theorem check_lr_3_2 : allPow2 6 128 (fun i => !(3 < killRound i) || btGet lrZ lrTbl_3 8 i == computeLR (boxAt i) hull_3) = true := by decide

private theorem check_lr_3_3 : allPow2 6 192 (fun i => !(3 < killRound i) || btGet lrZ lrTbl_3 8 i == computeLR (boxAt i) hull_3) = true := by decide

private theorem check_lr_3 : allPow2 8 0 (fun i => !(3 < killRound i) || btGet lrZ lrTbl_3 8 i == computeLR (boxAt i) hull_3) = true :=
  allPow2_8_of_6 check_lr_3_0 check_lr_3_1 check_lr_3_2 check_lr_3_3

private theorem check_kills_3 : allPow2 8 0 (fun i => !(killRound i == 4) || checkKilledAt 3 hull_3 lrTbl_3 i) = true := by decide

def hull_4 : List Pt32 := [(-18, -12), (-2, -12), (4, -8), (4, 8), (-2, 12), (-18, 12)]

def lrTbl_4 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node (.node (.node lrZ16
      (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-202148438,208648681,103698730,176574707,-426132203,74820251,200622558⟩, ⟨1718750000,1976562500,1718750000,1847656250,1813064574,2038421630,2103698730,2176574707,2005645751,1787551879,1684738159⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,140380859,185791015,-321502687,-5594402,116608192⟩, ⟨1765625000,1929687500,1742187500,1824218750,1813781737,2059936523,2140380859,2185791015,1967956542,1829315185,1800567626⟩))
      lrZ8))
      (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,185791015,140380859,-5594402,-321502687,-228698731⟩, ⟨1929687500,1765625000,1824218750,1742187500,1813781737,2059936523,2185791015,2140380859,1829315185,1967956542,2139343261⟩)
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,208648681,176574707,103698730,74820251,-426132203,-348907471⟩, ⟨1976562500,1718750000,1847656250,1718750000,1813064574,2038421630,2176574707,2103698730,1787551879,2005645751,2219573974⟩)
        lrZ)
      lrZ8)))
      (.node (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,179908751,84869384,154632568,-407051087,90011596,204010009⟩, ⟨1734375000,1992187500,1742187500,1871093750,1833789825,2031272888,2084869384,2154632568,2015869140,1797592163,1684761046⟩)
        (⟨0,0,0,0,-179687500,193786620,103027343,162597656,-355834962,50520987,162597656⟩, ⟨1757812500,1968750000,1753906250,1859375000,1834197998,2043518066,2103027343,2162597656,1996948242,1818908691,1745239257⟩)
        (⟨0,0,0,0,-157226563,151428222,55847167,133117675,-387924195,103790283,206817626⟩, ⟨1750000000,2007812500,1765625000,1894531250,1854522704,2024353027,2055847167,2133117675,2025772094,1807723999,1685470581⟩)
        (⟨0,0,0,0,-157226563,163749694,82763671,139648437,-337829590,65856933,165405273⟩, ⟨1773437500,1984375000,1777343750,1882812500,1854885100,2035224914,2082763671,2139648437,2007095336,1828880310,1744598388⟩)
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,111793517,27862548,110076904,-368751526,117782592,207565307⟩, ⟨1765625000,2023437500,1789062500,1917968750,1874927520,2007591247,2027862548,2110076904,2035705566,1817947387,1686866759⟩)
        (⟨0,0,0,0,-134765625,133972167,55236816,117126464,-319778443,79437255,167816162⟩, ⟨1789062500,2000000000,1800781250,1906250000,1875579833,2027160644,2055236816,2117126464,2017013549,1838943481,1744644165⟩)
        (⟨0,0,0,0,-112304688,74493408,1892089,79162597,-349533082,131988525,208892822⟩, ⟨1781250000,2039062500,1812500000,1941406250,1895401000,1992889404,2001892089,2079162597,2045700073,1828262329,1688949584⟩)
        (⟨0,0,0,0,-112304688,95115661,27526855,92346191,-301681519,93231200,168487548⟩, ⟨1804687500,2015625000,1824218750,1929687500,1896007537,2011085510,2027526855,2092346191,2026924133,1849098205,1745376586⟩)
        (⟨0,0,0,0,-179687500,205459594,121124267,165710449,-304664612,10135173,120817323⟩, ⟨1781250000,1945312500,1765625000,1847656250,1834541320,2053817749,2121124267,2165710449,1978027343,1839736938,1803306579⟩)
        (⟨0,0,0,0,-179687500,212463378,133544921,167236328,-253540040,-30607611,75675495⟩, ⟨1804687500,1921875000,1777343750,1835937500,1834747314,2059997558,2133544921,2167236328,1959106445,1859985351,1854888916⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,175811767,99365234,145263671,-287780763,25507778,123291015⟩, ⟨1796875000,1960937500,1789062500,1871093750,1855239867,2045867919,2099365234,2145263671,1988098144,1849945068,1803039550⟩)
        (⟨0,0,0,0,-157226563,183334350,113525390,145751953,-237777710,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855461120,2052505493,2113525390,2145751953,1969100952,1870277404,1856536864⟩)
        (⟨0,0,0,0,-179687500,219985961,145812988,168488718,-206687928,-73455812,30038475⟩, ⟨1828125000,1898437500,1789062500,1824218750,1834968566,2066635131,2145812988,2169128417,1939804077,1880157470,1906753539⟩)
        (⟨0,0,0,0,-179687500,223928832,158039538,163898913,-161315919,-116210938,-17578125⟩, ⟨1851562500,1875000000,1800781250,1812500000,1835205078,2073730468,2158691406,2171386718,1919921875,1900024414,1955200195⟩)
        (⟨0,0,0,0,-157226563,189819335,124877929,146606445,-189773561,-57403565,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855651854,2058227539,2124877929,2146606445,1949981689,1890457153,1907608032⟩)
        (⟨0,0,0,0,-157226563,194488525,136840820,142903010,-144851685,-100082398,-13458252⟩, ⟨1867187500,1890625000,1824218750,1835937500,1855857848,2064407348,2136840820,2147827148,1930145263,1910293579,1956512450⟩)
        (⟨0,0,0,0,-134765625,144477843,77667236,121795654,-270851136,40523409,125518798⟩, ⟨1812500000,1976562500,1812500000,1894531250,1875888824,2036430358,2077667236,2121795654,1998168945,1859848022,1801734923⟩)
        (⟨0,0,0,0,-134765625,153686522,92712402,123901367,-221969605,-219375,82608182⟩, ⟨1835937500,1953125000,1824218750,1882812500,1876159667,2044555664,2092712402,2123901367,1979095458,1880538940,1857894897⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,113403320,51147460,98266601,-253875733,54260253,127502441⟩, ⟨1828125000,1992187500,1835937500,1917968750,1896545409,2027221679,2051147460,2098266601,2008087158,1869842529,1801116943⟩)
        (⟨0,0,0,0,-112304688,122093200,69580078,101074218,-206115723,14439284,84350585⟩, ⟨1851562500,1968750000,1847656250,1906250000,1896800994,2034889221,2069580078,2101074218,1989089965,1890495300,1856170653⟩)
        (⟨0,0,0,0,-134765625,159133910,103332519,123718261,-173301697,-41809083,36971161⟩, ⟨1859375000,1929687500,1835937500,1871093750,1876319885,2049362182,2103332519,2123718261,1960021972,1900619506,1908164977⟩)
        (⟨0,0,0,0,-134765625,164155883,114379882,121060727,-128829957,-84411622,-9887696⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876495361,2054626464,2114379882,2123901367,1940307617,1920501708,1957305908⟩)
        (⟨0,0,0,0,-112304688,127929687,81176757,100463867,-158401490,-26672364,39694717⟩, ⟨1875000000,1945312500,1859375000,1894531250,1896972655,2040039062,2081176757,2100463867,1969940185,1910751342,1908432006⟩)
        (⟨0,0,0,0,-112304688,132858276,91308593,98372065,-113250733,-69198609,-6866456⟩, ⟨1898437500,1921875000,1871093750,1882812500,1897117614,2044387817,2091308593,2099609375,1950408935,1930648803,1957580565⟩)
        (⟨0,0,0,0,-179687500,223928832,163898913,158039538,-116210938,-161315919,-67138672⟩, ⟨1875000000,1851562500,1812500000,1800781250,1835205078,2073730468,2171386718,2158691406,1900024414,1919921875,2003906249⟩)
        (⟨0,0,0,0,-179687500,219985961,168488718,145812988,-73455812,-206687928,-117263794⟩, ⟨1898437500,1828125000,1824218750,1789062500,1834968566,2066635131,2169128417,2145812988,1880157470,1939804077,2052520751⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,136840820,-100082398,-144851685,-62683106⟩, ⟨1890625000,1867187500,1835937500,1824218750,1855857848,2064407348,2147827148,2136840820,1910293579,1930145263,2004867553⟩)
        (⟨0,0,0,0,-157226563,189819335,146606445,124877929,-57403565,-189773561,-113128663⟩, ⟨1914062500,1843750000,1847656250,1812500000,1855651854,2058227539,2146606445,2124877929,1890457153,1949981689,2053131103⟩)
        (⟨0,0,0,0,-179687500,212463378,167236328,133544921,-30607611,-253540040,-170104981⟩, ⟨1921875000,1804687500,1835937500,1777343750,1834747314,2059997558,2167236328,2133544921,1859985351,1959106445,2097900390⟩)
        (⟨0,0,0,0,-179687500,205459594,165710449,121124267,10135173,-304664612,-222610474⟩, ⟨1945312500,1781250000,1847656250,1765625000,1834541320,2053817749,2165710449,2121124267,1839736938,1978027343,2138687133⟩)
        (⟨0,0,0,0,-157226563,183334350,145751953,113525390,-15235007,-237777710,-165161133⟩, ⟨1937500000,1820312500,1859375000,1800781250,1855461120,2052505493,2145751953,2113525390,1870277404,1969100952,2096649169⟩)
        (⟨0,0,0,0,-157226563,175811767,145263671,99365234,25507778,-287780763,-220825196⟩, ⟨1960937500,1796875000,1871093750,1789062500,1855239867,2045867919,2145263671,2099365234,1849945068,1988098144,2138061522⟩)
        (⟨0,0,0,0,-134765625,164155883,121060727,114379882,-84411622,-128829957,-58776856⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876495361,2054626464,2123901367,2114379882,1920501708,1940307617,2005310058⟩)
        (⟨0,0,0,0,-134765625,159133910,123718261,103332519,-41809083,-173301697,-109329224⟩, ⟨1929687500,1859375000,1871093750,1835937500,1876319885,2049362182,2123718261,2103332519,1900619506,1960021972,2053222656⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132858276,98372065,91308593,-69198609,-113250733,-55419922⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897117614,2044387817,2099609375,2091308593,1930648803,1950408935,2005233764⟩)
        (⟨0,0,0,0,-112304688,127929687,100463867,81176757,-26672364,-158401490,-105865479⟩, ⟨1945312500,1875000000,1894531250,1859375000,1896972655,2040039062,2100463867,2081176757,1910751342,1969940185,2051544188⟩)
        (⟨0,0,0,0,-134765625,153686522,123901367,92712402,-219375,-221969605,-161041260⟩, ⟨1953125000,1835937500,1882812500,1824218750,1876159667,2044555664,2123901367,2092712402,1880538940,1979095458,2095428466⟩)
        (⟨0,0,0,0,-134765625,144477843,121795654,77667236,40523409,-270851136,-218673707⟩, ⟨1976562500,1812500000,1894531250,1812500000,1875888824,2036430358,2121795654,2077667236,1859848022,1998168945,2137466430⟩)
        lrZ
        (⟨0,0,0,0,-112304688,113403320,98266601,51147460,54260253,-253875733,-215881348⟩, ⟨1992187500,1828125000,1917968750,1835937500,1896545409,2027221679,2098266601,2051147460,1869842529,2008087158,2136138915⟩)
        (⟨0,0,0,0,-179687500,193786620,162597656,103027343,50520987,-355834962,-283447266⟩, ⟨1968750000,1757812500,1859375000,1753906250,1834197998,2043518066,2162597656,2103027343,1818908691,1996948242,2179443358⟩)
        (⟨0,0,0,0,-179687500,179908751,154632568,84869384,90011596,-407051087,-345199585⟩, ⟨1992187500,1734375000,1871093750,1742187500,1833789825,2031272888,2154632568,2084869384,1797592163,2015869140,2220169067⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,163749694,139648437,82763671,65856933,-337829590,-280517579⟩, ⟨1984375000,1773437500,1882812500,1777343750,1854885100,2035224914,2139648437,2082763671,1828880310,2007095336,2179443359⟩)
        (⟨0,0,0,0,-157226563,151428222,133117675,55847167,103790283,-387924195,-340850831⟩, ⟨2007812500,1750000000,1894531250,1765625000,1854522704,2024353027,2133117675,2055847167,1807723999,2025772094,2219192504⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,133972167,117126464,55236816,79437255,-319778443,-276947022⟩, ⟨2000000000,1789062500,1906250000,1800781250,1875579833,2027160644,2117126464,2055236816,1838943481,2017013549,2178329467⟩)
        (⟨0,0,0,0,-134765625,111793517,110076904,27862548,117782592,-368751526,-335861207⟩, ⟨2023437500,1765625000,1917968750,1789062500,1874927520,2007591247,2110076904,2027862548,1817947387,2035705566,2217308044⟩))))))
      (.node (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,95115661,92346191,27526855,93231200,-301681519,-272735596⟩, ⟨2015625000,1804687500,1929687500,1824218750,1896007537,2011085510,2092346191,2027526855,1849098205,2026924133,2176315307⟩)
        (⟨0,0,0,0,-112304688,74493408,79162597,1892089,131988525,-349533082,-330230713⟩, ⟨2039062500,1781250000,1941406250,1812500000,1895401000,1992889404,2079162597,2001892089,1828262329,2045700073,2215957641⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8)
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-89843750,39527892,-22064209,50628662,-330268860,144783019,210800170⟩, ⟨1796875000,2054687500,1835937500,1964843750,1915943145,1980247497,1977935791,2050628662,2055572509,1838668823,1691719054⟩)
        (⟨0,0,0,0,-89843750,58593749,1831054,62622070,-283538819,107025146,169738769⟩, ⟨1820312500,2031250000,1847656250,1953125000,1916503906,1997070312,2001831054,2062622070,2036895751,1859344482,1746795654⟩))
      (BinTree.of8
        (⟨0,0,0,0,-67382813,6896972,-44006348,24475097,-313888551,157760620,208648681⟩, ⟨1812500000,2070312500,1859375000,1988281250,1936553954,1969665527,1955993652,2024475097,2065017700,1849166870,1695175170⟩)
        (⟨0,0,0,0,-67382813,24406433,-21850586,35278320,-265350342,119720458,170471191⟩, ⟨1835937500,2046875000,1871093750,1976562500,1937068938,1985115051,1978149414,2035278320,2046562194,1869682312,1748901366⟩)
        lrZ
        (⟨0,0,0,0,-44921875,-23399354,-63934327,701904,-300437928,168090819,206588745⟩, ⟨1828125000,2085937500,1882812500,2011718750,1957233428,1961143493,1936065673,2000701904,2074645996,1859756469,1699317931⟩)
        (⟨0,0,0,0,-44921875,-7446290,-43518067,10314941,-251876832,131500244,168365478⟩, ⟨1851562500,2062500000,1894531250,2000000000,1957702636,1975219726,1956481933,2010314941,2056167602,1880111694,1751693725⟩)
        lrZ
        (⟨0,0,0,0,-22460938,-36964417,-63171387,-12268067,-237762452,142112731,167816162⟩, ⟨1867187500,2078125000,1917968750,2023437500,1978404998,1967384338,1936828613,1987731933,2065956115,1890289306,1751625060⟩)
        (⟨0,0,0,0,-89843750,75325011,23712158,72235107,-236854554,67855834,128097534⟩, ⟨1843750000,2007812500,1859375000,1941406250,1916996002,2011833190,2023712158,2072235107,2017974853,1879928588,1801185607⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,89721679,43579101,76538085,-190216065,28259277,85876464⟩, ⟨1867187500,1984375000,1871093750,1929687500,1917419433,2024536132,2043579101,2076538085,1998992919,1900421142,1854888916⟩)
        (⟨0,0,0,0,-67382813,39581298,-1708985,43701171,-219787599,81115722,129272460⟩, ⟨1859375000,2023437500,1882812500,1964843750,1937515258,1998504638,1998291015,2043701171,2027923583,1890106201,1801940917⟩)
        (⟨0,0,0,0,-67382813,52421569,16418457,49743652,-174270630,41656493,86395263⟩, ⟨1882812500,2000000000,1894531250,1953125000,1937892913,2009834289,2016418457,2049743652,2008857727,1910438537,1854293822⟩)
        (⟨0,0,0,0,-89843750,96206664,58410644,76843261,-143623353,-12358786,41900634⟩, ⟨1890625000,1960937500,1882812500,1917968750,1917610168,2030258178,2058410644,2076843261,1979858398,1920822143,1907905578⟩)
        (⟨0,0,0,0,-89843750,100097655,67626953,74837023,-98114015,-54443360,-4394532⟩, ⟨1914062500,1937500000,1894531250,1906250000,1917724609,2033691406,2067626953,2074951171,1960449218,1940734863,1957336425⟩)
        (⟨0,0,0,0,-67382813,62927246,32531738,51940917,-128799439,1434326,42938232⟩, ⟨1906250000,1976562500,1906250000,1941406250,1938201903,2019104003,2032531738,2051940917,1989730834,1930679321,1905960083⟩)
        (⟨0,0,0,0,-67382813,66818237,43334960,49926757,-83419800,-40145875,-2475960⟩, ⟨1929687500,1953125000,1917968750,1929687500,1938316344,2022537231,2043334960,2049926757,1970428466,1950736999,1956253051⟩)
        (⟨0,0,0,0,-44921875,6172179,-25115967,17547607,-204368592,93856811,128585815⟩, ⟨1875000000,2039062500,1906250000,1988281250,1958103179,1987236022,1974884033,2017547607,2037506103,1900375366,1803382873⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,17456054,-8728028,22399902,-158279420,54641723,87249755⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958435058,1997192382,1991271972,2022399902,2018661499,1920547485,1854385375⟩)
        (⟨0,0,0,0,-22460938,-24902344,-46508790,-6225586,-190643312,104858398,127990722⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978759765,1978027343,1953491210,1993774414,2047271728,1910644531,1804321289⟩)
        (⟨0,0,0,0,-22460938,-15174866,-31860352,-2563477,-144577027,66551207,86608886⟩, ⟨1914062500,2031250000,1941406250,2000000000,1979045867,1986610412,1968139648,1997436523,2028404235,1930747985,1855163573⟩)
        (⟨0,0,0,0,-44921875,-10894776,-22705079,-9521485,-113952637,-27648926,-3784180⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958663940,1990386962,1977294921,1990478515,1980010986,1940582275,1901428222⟩)
        (⟨0,0,0,0,-89843750,100097655,74837023,67626953,-54443360,-98114015,-52795411⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917724609,2033691406,2074951171,2067626953,1940734863,1960449218,2004638671⟩)
        (⟨0,0,0,0,-89843750,96206664,76843261,58410644,-12358786,-143623353,-103500367⟩, ⟨1960937500,1890625000,1917968750,1882812500,1917610168,2030258178,2076843261,2058410644,1920822143,1979858398,2049758911⟩)
        (⟨0,0,0,0,-67382813,66818237,49926757,43334960,-40145875,-83419800,-50811768⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938316344,2022537231,2049926757,2043334960,1950736999,1970428466,2003524780⟩)
        (⟨0,0,0,0,-67382813,62927246,51940917,32531738,1434326,-128799439,-102264405⟩, ⟨1976562500,1906250000,1941406250,1906250000,1938201903,2019104003,2051940917,2032531738,1930679321,1989730834,2047775268⟩)))
      (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-89843750,75325011,72235107,23712158,67855834,-236854554,-212448121⟩, ⟨2007812500,1843750000,1941406250,1859375000,1916996002,2011833190,2072235107,2023712158,1879928588,2017974853,2133995056⟩)
        (⟨0,0,0,0,-67382813,52421569,49743652,16418457,41656493,-174270630,-154998780⟩, ⟨2000000000,1882812500,1953125000,1894531250,1937892913,2009834289,2049743652,2016418457,1910438537,2008857727,2090347290⟩)
        (⟨0,0,0,0,-67382813,39581298,43701171,-1708985,81115722,-219787599,-208374024⟩, ⟨2023437500,1859375000,1964843750,1882812500,1937515258,1998504638,2043701171,1998291015,1890106201,2027923583,2132385253⟩)
        (⟨0,0,0,0,-44921875,-10894776,-9521485,-22705079,-27648926,-113952637,-100708008⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958663940,1990386962,1990478515,1977294921,1940582275,1980010986,1996276855⟩)
        (⟨0,0,0,0,-44921875,17456054,22399902,-8728028,54641723,-158279420,-151702881⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958435058,1997192382,2022399902,1991271972,1920547485,2018661499,2087997436⟩)
        (⟨0,0,0,0,-44921875,6172179,17547607,-25115967,93856811,-204368592,-203659058⟩, ⟨2039062500,1875000000,1988281250,1906250000,1958103179,1987236022,2017547607,1974884033,1900375366,2037506103,2128379821⟩)
        (⟨0,0,0,0,-22460938,-15174866,-2563477,-31860352,66551207,-144577027,-147766114⟩, ⟨2031250000,1914062500,2000000000,1941406250,1979045867,1986610412,1997436523,1968139648,1930747985,2028404235,2084655761⟩))
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-24902344,-6225586,-46508790,104858398,-190643312,-199951172⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978759765,1978027343,1993774414,1953491210,1910644531,2047271728,2125152587⟩)
        (⟨0,0,0,0,-89843750,58593749,62622070,1831054,107025146,-283538819,-267883301⟩, ⟨2031250000,1820312500,1953125000,1847656250,1916503906,1997070312,2062622070,2001831054,1859344482,2036895751,2174835204⟩)
        (⟨0,0,0,0,-89843750,39527892,50628662,-22064209,144783019,-330268860,-323959351⟩, ⟨2054687500,1796875000,1964843750,1835937500,1915943145,1980247497,2050628662,1977935791,1838668823,2055572509,2215141296⟩)
        (⟨0,0,0,0,-67382813,24406433,35278320,-21850586,119720458,-265350342,-262390137⟩, ⟨2046875000,1835937500,1976562500,1871093750,1937068938,1985115051,2035278320,1978149414,1869682312,2046562194,2171875000⟩)
        (⟨0,0,0,0,-67382813,6896972,24475097,-44006348,157760620,-313888551,-317047120⟩, ⟨2070312500,1812500000,1988281250,1859375000,1936553954,1969665527,2024475097,1955993652,1849166870,2065017700,2209121703⟩)
        lrZ
        lrZ
        lrZ))))
      (.node (.node (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-44921875,-7446290,10314941,-43518067,131500244,-251876832,-256256104⟩, ⟨2062500000,1851562500,2000000000,1894531250,1957702636,1975219726,2010314941,1956481933,1880111694,2056167602,2167251586⟩)
        (⟨0,0,0,0,-44921875,-23399354,701904,-63934327,168090819,-300437928,-309494019⟩, ⟨2085937500,1828125000,2011718750,1882812500,1957233428,1961143493,2000701904,1936065673,1859756469,2074645996,2204612731⟩)
        (⟨0,0,0,0,-22460938,-36964417,-12268067,-63171387,142112731,-237762452,-253829957⟩, ⟨2078125000,1867187500,2023437500,1917968750,1978404998,1967384338,1987731933,1936828613,1890289306,2065956115,2164138793⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,0,-103393555,-106689454,-72998047,-176391602,72448730,77270507⟩, ⟨1906250000,2046875000,1953125000,2023437500,1999084472,1945190429,1893310546,1927001953,2037048339,1920227050,1797546386⟩)
        (⟨0,0,0,0,0,-83160401,-75927735,-65673829,-86242676,-4577637,-6958008⟩, ⟨1953125000,2000000000,1976562500,2000000000,1999679565,1963043212,1924072265,1934326171,1999176025,1960479736,1898620605⟩)
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        (⟨0,0,0,0,0,-103393555,-72998047,-106689454,72448730,-176391602,-200317383⟩, ⟨2046875000,1906250000,2023437500,1953125000,1999084472,1945190429,1927001953,1893310546,1920227050,2037048339,2069641113⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))
      lrZ32)))

private theorem check_hull_4 : allPow2 8 0 (fun i => !(4 < killRound i) || boxInHull (boxAt i) hull_4) = true := by decide

private theorem check_lr_4_0 : allPow2 6 0 (fun i => !(4 < killRound i) || btGet lrZ lrTbl_4 8 i == computeLR (boxAt i) hull_4) = true := by decide

private theorem check_lr_4_1 : allPow2 6 64 (fun i => !(4 < killRound i) || btGet lrZ lrTbl_4 8 i == computeLR (boxAt i) hull_4) = true := by decide

private theorem check_lr_4_2 : allPow2 6 128 (fun i => !(4 < killRound i) || btGet lrZ lrTbl_4 8 i == computeLR (boxAt i) hull_4) = true := by decide

private theorem check_lr_4_3 : allPow2 6 192 (fun i => !(4 < killRound i) || btGet lrZ lrTbl_4 8 i == computeLR (boxAt i) hull_4) = true := by decide

private theorem check_lr_4 : allPow2 8 0 (fun i => !(4 < killRound i) || btGet lrZ lrTbl_4 8 i == computeLR (boxAt i) hull_4) = true :=
  allPow2_8_of_6 check_lr_4_0 check_lr_4_1 check_lr_4_2 check_lr_4_3

private theorem check_kills_4 : allPow2 8 0 (fun i => !(killRound i == 5) || checkKilledAt 4 hull_4 lrTbl_4 i) = true := by decide

def hull_5 : List Pt32 := [(-18, -8), (-16, -12), (-14, -12), (0, -10), (4, -8), (4, 8), (0, 10), (-14, 12), (-16, 12), (-18, 8)]

def lrTbl_5 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node (.node (.node lrZ16
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,140380859,185791015,-320129396,-5594402,116608192⟩, ⟨1765625000,1929687500,1742187500,1824218750,1813781737,2059936523,2140380859,2185791015,1967956542,1829864501,1805511474⟩))
      lrZ8))
      (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,185791015,140380859,-5594402,-320129396,-223571778⟩, ⟨1929687500,1765625000,1824218750,1742187500,1813781737,2059936523,2185791015,2140380859,1829864501,1967956542,2139343261⟩)
        lrZ
        lrZ
        lrZ))
      lrZ16))
      (.node (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,190025329,85601806,163101196,-403617859,90011596,204010009⟩, ⟨1734375000,1992187500,1742187500,1871093750,1834087371,2040199279,2085601806,2163101196,2015869140,1797859191,1687263488⟩)
        (⟨0,0,0,0,-179687500,198974608,109619140,164550781,-353393556,50520987,162597656⟩, ⟨1757812500,1968750000,1753906250,1859375000,1834350585,2048095703,2109619140,2164550781,1996948242,1819030761,1746520996⟩)
        lrZ
        (⟨0,0,0,0,-157226563,171401977,84411621,145141601,-335395813,65856933,165405273⟩, ⟨1773437500,1984375000,1777343750,1882812500,1855110167,2041976928,2084411621,2145141601,2007095336,1829063415,1746330260⟩)
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,133972167,56152343,122619628,-317413331,79437255,168273925⟩, ⟨1789062500,2000000000,1800781250,1906250000,1875579833,2027160644,2056152343,2122619628,2017242431,1839172363,1746704101⟩)
        lrZ
        (⟨0,0,0,0,-112304688,96282958,29388427,92681884,-299446106,93231200,170524597⟩, ⟨1804687500,2015625000,1824218750,1929687500,1896041869,2012115478,2029388427,2092681884,2027217864,1849357604,1747642516⟩)
        (⟨0,0,0,0,-179687500,205459594,121887207,165710449,-303153992,10135173,120817323⟩, ⟨1781250000,1945312500,1765625000,1847656250,1834541320,2053817749,2121887207,2165710449,1978027343,1840118408,1805213927⟩)
        (⟨0,0,0,0,-179687500,212463378,133544921,167236328,-252899171,-30607611,75675495⟩, ⟨1804687500,1921875000,1777343750,1835937500,1834747314,2059997558,2133544921,2167236328,1959106445,1860305786,1857864379⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,177368164,102783203,145263671,-286193849,25507778,123291015⟩, ⟨1796875000,1960937500,1789062500,1871093750,1855285644,2047241210,2102783203,2145263671,1988098144,1850006103,1803741455⟩)
        (⟨0,0,0,0,-157226563,183334350,113525390,145751953,-236976624,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855461120,2052505493,2113525390,2145751953,1969100952,1870586395,1859340667⟩)
        (⟨0,0,0,0,-179687500,219985961,145812988,168488718,-203647614,-73455812,30038475⟩, ⟨1828125000,1898437500,1789062500,1824218750,1834968566,2066635131,2145812988,2169128417,1939804077,1880157470,1906753539⟩)
        (⟨0,0,0,0,-179687500,223928832,158039538,163898913,-159423829,-116210938,-17578125⟩, ⟨1851562500,1875000000,1800781250,1812500000,1835205078,2073730468,2158691406,2171386718,1919921875,1900024414,1955200195⟩)
        (⟨0,0,0,0,-157226563,189819335,124877929,146606445,-188034059,-57403565,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855651854,2058227539,2124877929,2146606445,1949981689,1890472412,1908416748⟩)
        (⟨0,0,0,0,-157226563,194488525,136840820,142903010,-143276215,-100082398,-13458252⟩, ⟨1867187500,1890625000,1824218750,1835937500,1855857848,2064407348,2136840820,2147827148,1930145263,1910293579,1956512450⟩)
        (⟨0,0,0,0,-134765625,148757934,79864501,124450683,-269248963,40523409,125518798⟩, ⟨1812500000,1976562500,1812500000,1894531250,1876014709,2040206909,2079864501,2124450683,1998168945,1859962463,1802833556⟩)
        (⟨0,0,0,0,-134765625,153686522,92895507,123901367,-221069337,-219375,82608182⟩, ⟨1835937500,1953125000,1824218750,1882812500,1876159667,2044555664,2092895507,2123901367,1979095458,1880676269,1858398437⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,113403320,51757812,101928710,-252319337,54260253,127807617⟩, ⟨1828125000,1992187500,1835937500,1917968750,1896545409,2027221679,2051757812,2101928710,2008239746,1869995117,1802490234⟩)
        (⟨0,0,0,0,-112304688,123519897,71655273,101684570,-205177308,14439284,84350585⟩, ⟨1851562500,1968750000,1847656250,1906250000,1896842956,2036148071,2071655273,2101684570,1989089965,1890556335,1856773375⟩)
        (⟨0,0,0,0,-134765625,159133910,103332519,123718261,-172935486,-41809083,36971161⟩, ⟨1859375000,1929687500,1835937500,1871093750,1876319885,2049362182,2103332519,2123718261,1960021972,1900726318,1909519195⟩)
        (⟨0,0,0,0,-134765625,164155883,114379882,121060727,-127548219,-84411622,-9887696⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876495361,2054626464,2114379882,2123901367,1940307617,1920501708,1957305908⟩)
        (⟨0,0,0,0,-112304688,127929687,81176757,100463867,-158020021,-26672364,39694717⟩, ⟨1875000000,1945312500,1859375000,1894531250,1896972655,2040039062,2081176757,2100463867,1969940185,1910888671,1909698486⟩)
        (⟨0,0,0,0,-112304688,132858276,91308593,98372065,-112239838,-69198609,-6866456⟩, ⟨1898437500,1921875000,1871093750,1882812500,1897117614,2044387817,2091308593,2099609375,1950408935,1930648803,1957580565⟩)
        (⟨0,0,0,0,-179687500,223928832,163898913,158039538,-116210938,-159423829,-67138672⟩, ⟨1875000000,1851562500,1812500000,1800781250,1835205078,2073730468,2171386718,2158691406,1900024414,1919921875,2003906249⟩)
        (⟨0,0,0,0,-179687500,219985961,168488718,145812988,-73455812,-203647614,-116424561⟩, ⟨1898437500,1828125000,1824218750,1789062500,1834968566,2066635131,2169128417,2145812988,1880157470,1939804077,2052520751⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,136840820,-100082398,-143276215,-62683106⟩, ⟨1890625000,1867187500,1835937500,1824218750,1855857848,2064407348,2147827148,2136840820,1910293579,1930145263,2004867553⟩)
        (⟨0,0,0,0,-157226563,189819335,146606445,124877929,-57403565,-188034059,-111633301⟩, ⟨1914062500,1843750000,1847656250,1812500000,1855651854,2058227539,2146606445,2124877929,1890472412,1949981689,2053131103⟩)
        (⟨0,0,0,0,-179687500,212463378,167236328,133544921,-30607611,-252899171,-166717530⟩, ⟨1921875000,1804687500,1835937500,1777343750,1834747314,2059997558,2167236328,2133544921,1860305786,1959106445,2097900390⟩)
        (⟨0,0,0,0,-179687500,205459594,165710449,121887207,10135173,-303153992,-221908570⟩, ⟨1945312500,1781250000,1847656250,1765625000,1834541320,2053817749,2165710449,2121887207,1840118408,1978027343,2138687133⟩)
        (⟨0,0,0,0,-157226563,183334350,145751953,113525390,-15235007,-236976624,-162025452⟩, ⟨1937500000,1820312500,1859375000,1800781250,1855461120,2052505493,2145751953,2113525390,1870586395,1969100952,2096649169⟩)
        (⟨0,0,0,0,-157226563,177368164,145263671,102783203,25507778,-286193849,-219909668⟩, ⟨1960937500,1796875000,1871093750,1789062500,1855285644,2047241210,2145263671,2102783203,1850006103,1988098144,2138061522⟩)
        (⟨0,0,0,0,-134765625,164155883,121060727,114379882,-84411622,-127548219,-58776856⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876495361,2054626464,2123901367,2114379882,1920501708,1940307617,2005310058⟩)
        (⟨0,0,0,0,-134765625,159133910,123718261,103332519,-41809083,-172935486,-107749939⟩, ⟨1929687500,1859375000,1871093750,1835937500,1876319885,2049362182,2123718261,2103332519,1900726318,1960021972,2053222656⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132858276,98372065,91308593,-69198609,-112239838,-55419922⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897117614,2044387817,2099609375,2091308593,1930648803,1950408935,2005233764⟩)
        (⟨0,0,0,0,-112304688,127929687,100463867,81176757,-26672364,-158020021,-104431153⟩, ⟨1945312500,1875000000,1894531250,1859375000,1896972655,2040039062,2100463867,2081176757,1910888671,1969940185,2051544188⟩)
        (⟨0,0,0,0,-134765625,153686522,123901367,92895507,-219375,-221069337,-160644532⟩, ⟨1953125000,1835937500,1882812500,1824218750,1876159667,2044555664,2123901367,2092895507,1880676269,1979095458,2095428466⟩)
        (⟨0,0,0,0,-134765625,148757934,124450683,79864501,40523409,-269248963,-217391968⟩, ⟨1976562500,1812500000,1894531250,1812500000,1876014709,2040206909,2124450683,2079864501,1859962463,1998168945,2137466430⟩)
        lrZ
        (⟨0,0,0,0,-112304688,113403320,101928710,51757812,54260253,-252319337,-214355469⟩, ⟨1992187500,1828125000,1917968750,1835937500,1896545409,2027221679,2101928710,2051757812,1869995117,2008239746,2136901854⟩)
        (⟨0,0,0,0,-179687500,198974608,164550781,109619140,50520987,-353393556,-281860352⟩, ⟨1968750000,1757812500,1859375000,1753906250,1834350585,2048095703,2164550781,2109619140,1819030761,1996948242,2179443358⟩)
        (⟨0,0,0,0,-179687500,190025329,163101196,85601806,90011596,-403617859,-342330933⟩, ⟨1992187500,1734375000,1871093750,1742187500,1834087371,2040199279,2163101196,2085601806,1797859191,2015869140,2220169067⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,171401977,145141601,84411621,65856933,-335395813,-278518677⟩, ⟨1984375000,1773437500,1882812500,1777343750,1855110167,2041976928,2145141601,2084411621,1829063415,2007095336,2179443359⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,133972167,122619628,56152343,79437255,-317413331,-274658204⟩, ⟨2000000000,1789062500,1906250000,1800781250,1875579833,2027160644,2122619628,2056152343,1839172363,2017242431,2179473876⟩)
        lrZ)))))
      (.node (.node (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,96282958,92681884,29388427,93231200,-299446106,-270278931⟩, ⟨2015625000,1804687500,1929687500,1824218750,1896041869,2012115478,2092681884,2029388427,1849357604,2027217864,2178508758⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8)
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-89843750,60668944,4394531,63964843,-282440187,107238769,172241210⟩, ⟨1820312500,2031250000,1847656250,1953125000,1916564941,1998901367,2004394531,2063964843,2037078857,1859619140,1749145507⟩))
      (BinTree.of8
        lrZ
        (⟨0,0,0,0,-67382813,27130126,-18829346,37384033,-265281678,120899199,170608520⟩, ⟨1835937500,2046875000,1871093750,1976562500,1937149047,1987518310,1981170654,2037384033,2046607971,1869956970,1751121520⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,-44921875,-4333497,-40283204,12939453,-251083375,131896972,169067382⟩, ⟨1851562500,2062500000,1894531250,2000000000,1957794189,1977966308,1959716796,2012939453,2056274414,1880233764,1752487182⟩)
        lrZ
        (⟨0,0,0,0,-22460938,-34370423,-61492920,-9368897,-236579896,142875670,168960571⟩, ⟨1867187500,2078125000,1917968750,2023437500,1978481292,1969673156,1938507080,1990631103,2066108703,1890441894,1752693175⟩)
        (⟨0,0,0,0,-89843750,76232909,25054931,72601318,-235488892,67855834,129524230⟩, ⟨1843750000,2007812500,1859375000,1941406250,1917022705,2012634277,2025054931,2072601318,2018177032,1880104064,1802711486⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,89721679,43945312,78735351,-189300538,28259277,86059570⟩, ⟨1867187500,1984375000,1871093750,1929687500,1917419433,2024536132,2043945312,2078735351,1999084472,1900512695,1855712890⟩)
        (⟨0,0,0,0,-67382813,41137695,122070,44799804,-219329835,81665039,130371093⟩, ⟨1859375000,2023437500,1882812500,1964843750,1937561034,1999877929,2000122070,2044799804,2027923583,1890289306,1803497314⟩)
        (⟨0,0,0,0,-67382813,53070068,17303466,50079345,-173591614,41656493,87303161⟩, ⟨1882812500,2000000000,1894531250,1953125000,1937911986,2010406494,2017303466,2050079345,2008983612,1910545349,1855216979⟩)
        (⟨0,0,0,0,-89843750,96206664,58410644,76843261,-143180848,-12358786,41900634⟩, ⟨1890625000,1960937500,1882812500,1917968750,1917610168,2030258178,2058410644,2076843261,1979858398,1920845031,1908149718⟩)
        (⟨0,0,0,0,-89843750,100097655,67626953,74837023,-97351075,-54443360,-4394532⟩, ⟨1914062500,1937500000,1894531250,1906250000,1917724609,2033691406,2067626953,2074951171,1960449218,1940734863,1957336425⟩)
        (⟨0,0,0,0,-67382813,62927246,32714843,52856445,-128356935,1434326,43029785⟩, ⟨1906250000,1976562500,1906250000,1941406250,1938201903,2019104003,2032714843,2052856445,1989776611,1930725097,1906372070⟩)
        (⟨0,0,0,0,-67382813,66818237,43334960,49926757,-83282471,-40145875,-2475960⟩, ⟨1929687500,1953125000,1917968750,1929687500,1938316344,2022537231,2043334960,2049926757,1970428466,1950759887,1956573485⟩)
        (⟨0,0,0,0,-44921875,8117675,-23040772,19134521,-204086304,94062804,128890991⟩, ⟨1875000000,2039062500,1906250000,1988281250,1958160400,1988952636,1976959228,2019134521,2037559509,1900505065,1804306029⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,18493651,-7568360,23193359,-158218385,55084228,87280273⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958465576,1998107910,1992431640,2023193359,2018676757,1920654296,1855285644⟩)
        (⟨0,0,0,0,-22460938,-22827149,-45043946,-4394532,-189819337,105346679,128662109⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978820800,1979858398,1954956054,1995605468,2047363281,1910736083,1804901123⟩)
        (⟨0,0,0,0,-22460938,-14007569,-30670167,-1556397,-144187928,66825866,86929321⟩, ⟨1914062500,2031250000,1941406250,2000000000,1979080199,1987640380,1969329833,1998443603,2028450012,1930770874,1855278014⟩)
        (⟨0,0,0,0,-44921875,-10375977,-22094727,-9155274,-113800049,-27465821,-3417969⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958679199,1990844726,1977905273,1990844726,1980010986,1940643310,1901947021⟩)
        (⟨0,0,0,0,-89843750,100097655,74837023,67626953,-54443360,-97351075,-52612305⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917724609,2033691406,2074951171,2067626953,1940734863,1960449218,2004638671⟩)
        (⟨0,0,0,0,-89843750,96206664,76843261,58410644,-12358786,-143180848,-103195191⟩, ⟨1960937500,1890625000,1917968750,1882812500,1917610168,2030258178,2076843261,2058410644,1920845031,1979858398,2049758911⟩)
        (⟨0,0,0,0,-67382813,66818237,49926757,43334960,-40145875,-83282471,-50422669⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938316344,2022537231,2049926757,2043334960,1950759887,1970428466,2003524780⟩)
        lrZ))
      (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-89843750,76232909,72601318,25054931,67855834,-235488892,-210800171⟩, ⟨2007812500,1843750000,1941406250,1859375000,1917022705,2012634277,2072601318,2025054931,1880104064,2018177032,2135517120⟩)
        (⟨0,0,0,0,-67382813,53070068,50079345,17303466,41656493,-173591614,-154006959⟩, ⟨2000000000,1882812500,1953125000,1894531250,1937911986,2010406494,2050079345,2017303466,1910545349,2008983612,2091304779⟩)
        (⟨0,0,0,0,-67382813,41137695,44799804,122070,81665039,-219329835,-206726075⟩, ⟨2023437500,1859375000,1964843750,1882812500,1937561034,1999877929,2044799804,2000122070,1890289306,2027923583,2132934569⟩)
        (⟨0,0,0,0,-44921875,-10375977,-9155274,-22094727,-27465821,-113800049,-100158692⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958679199,1990844726,1990844726,1977905273,1940643310,1980010986,1996459960⟩)
        (⟨0,0,0,0,-44921875,18493651,23193359,-7568360,55084228,-158218385,-150848389⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958465576,1998107910,2023193359,1992431640,1920654296,2018676757,2088073729⟩)
        (⟨0,0,0,0,-44921875,8117675,19134521,-23040772,94062804,-204086304,-202850342⟩, ⟨2039062500,1875000000,1988281250,1906250000,1958160400,1988952636,2019134521,1976959228,1900505065,2037559509,2128746032⟩)
        (⟨0,0,0,0,-22460938,-14007569,-1556397,-30670167,66825866,-144187928,-147720337⟩, ⟨2031250000,1914062500,2000000000,1941406250,1979080199,1987640380,1998443603,1969329833,1930770874,2028450012,2084999084⟩))
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-22827149,-4394532,-45043946,105346679,-189819337,-199523926⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978820800,1979858398,1995605468,1954956054,1910736083,2047363281,2125854491⟩)
        (⟨0,0,0,0,-89843750,60668944,63964843,4394531,107238769,-282440187,-265380860⟩, ⟨2031250000,1820312500,1953125000,1847656250,1916564941,1998901367,2063964843,2004394531,1859619140,2037078857,2177215575⟩)
        lrZ
        (⟨0,0,0,0,-67382813,27130126,37384033,-18829346,120899199,-265281678,-260330201⟩, ⟨2046875000,1835937500,1976562500,1871093750,1937149047,1987518310,2037384033,1981170654,1869956970,2046607971,2172126770⟩)
        lrZ
        lrZ
        lrZ
        lrZ))))
      (.node (.node (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-44921875,-4333497,12939453,-40283204,131896972,-251083375,-255645752⟩, ⟨2062500000,1851562500,2000000000,1894531250,1957794189,1977966308,2012939453,1959716796,1880233764,2056274414,2168029784⟩)
        lrZ
        (⟨0,0,0,0,-22460938,-34370423,-9368897,-61492920,142875670,-236579896,-252914429⟩, ⟨2078125000,1867187500,2023437500,1917968750,1978481292,1969673156,1990631103,1938507080,1890441894,2066108703,2165321350⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,0,-101318360,-104980469,-70800782,-175903321,72814941,78002929⟩, ⟨1906250000,2046875000,1953125000,2023437500,1999145507,1947021484,1895019531,1929199218,2037170410,1920288085,1797973632⟩)
        (⟨0,0,0,0,0,-82641602,-75561524,-65063477,-86059571,-4425049,-6408692⟩, ⟨1953125000,2000000000,1976562500,2000000000,1999694824,1963500976,1924438476,1934936523,1999237060,1960479736,1898803710⟩)
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        (⟨0,0,0,0,0,-101318360,-70800782,-104980469,72814941,-175903321,-199951172⟩, ⟨2046875000,1906250000,2023437500,1953125000,1999145507,1947021484,1929199218,1895019531,1920288085,2037170410,2070495605⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))
      lrZ32)))

private theorem check_hull_5 : allPow2 8 0 (fun i => !(5 < killRound i) || boxInHull (boxAt i) hull_5) = true := by decide

private theorem check_lr_5_0 : allPow2 6 0 (fun i => !(5 < killRound i) || btGet lrZ lrTbl_5 8 i == computeLR (boxAt i) hull_5) = true := by decide

private theorem check_lr_5_1 : allPow2 6 64 (fun i => !(5 < killRound i) || btGet lrZ lrTbl_5 8 i == computeLR (boxAt i) hull_5) = true := by decide

private theorem check_lr_5_2 : allPow2 6 128 (fun i => !(5 < killRound i) || btGet lrZ lrTbl_5 8 i == computeLR (boxAt i) hull_5) = true := by decide

private theorem check_lr_5_3 : allPow2 6 192 (fun i => !(5 < killRound i) || btGet lrZ lrTbl_5 8 i == computeLR (boxAt i) hull_5) = true := by decide

private theorem check_lr_5 : allPow2 8 0 (fun i => !(5 < killRound i) || btGet lrZ lrTbl_5 8 i == computeLR (boxAt i) hull_5) = true :=
  allPow2_8_of_6 check_lr_5_0 check_lr_5_1 check_lr_5_2 check_lr_5_3

private theorem check_kills_5 : allPow2 8 0 (fun i => !(killRound i == 6) || checkKilledAt 5 hull_5 lrTbl_5 i) = true := by decide

def hull_6 : List Pt32 := [(-18, -8), (-16, -10), (0, -10), (4, -8), (4, 8), (0, 10), (-16, 10), (-18, 8)]

def lrTbl_6 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node (.node (.node lrZ16
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,140380859,185791015,-315734864,-5594402,116608192⟩, ⟨1765625000,1929687500,1742187500,1824218750,1813781737,2059936523,2140380859,2185791015,1967956542,1829864501,1805511474⟩))
      lrZ8))
      (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-202148438,233032226,185791015,140380859,-5594402,-315734864,-223205567⟩, ⟨1929687500,1765625000,1824218750,1742187500,1813781737,2059936523,2185791015,2140380859,1829864501,1967956542,2139343261⟩)
        lrZ
        lrZ
        lrZ))
      lrZ16))
      (.node (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,198974608,109619140,164550781,-349761964,50520987,162597656⟩, ⟨1757812500,1968750000,1753906250,1859375000,1834350585,2048095703,2109619140,2164550781,1996948242,1819732666,1752227783⟩)
        lrZ
        (⟨0,0,0,0,-157226563,171401977,89523315,145141601,-332633973,65856933,165405273⟩, ⟨1773437500,1984375000,1777343750,1882812500,1855110167,2041976928,2089523315,2145141601,2007095336,1829639434,1750980376⟩)
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,141754149,63476562,123535156,-316116334,79437255,168273925⟩, ⟨1789062500,2000000000,1800781250,1906250000,1875808715,2034027099,2063476562,2123535156,2017242431,1839630126,1750366210⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,205459594,121887207,165710449,-299648285,10135173,120817323⟩, ⟨1781250000,1945312500,1765625000,1847656250,1834541320,2053817749,2121887207,2165710449,1978027343,1840259552,1807941436⟩)
        (⟨0,0,0,0,-179687500,212463378,133544921,167236328,-249603272,-30607611,75675495⟩, ⟨1804687500,1921875000,1777343750,1835937500,1834747314,2059997558,2133544921,2167236328,1959106445,1860305786,1857864379⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,177368164,102783203,145263671,-283493043,25507778,123291015⟩, ⟨1796875000,1960937500,1789062500,1871093750,1855285644,2047241210,2102783203,2145263671,1988098144,1850509643,1807846069⟩)
        (⟨0,0,0,0,-157226563,183334350,113525390,145751953,-234424592,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855461120,2052505493,2113525390,2145751953,1969100952,1870586395,1859340667⟩)
        (⟨0,0,0,0,-179687500,219985961,145812988,168488718,-203647614,-73455812,30038475⟩, ⟨1828125000,1898437500,1789062500,1824218750,1834968566,2066635131,2145812988,2169128417,1939804077,1880157470,1906753539⟩)
        (⟨0,0,0,0,-179687500,223928832,158039538,163898913,-159423829,-116210938,-17578125⟩, ⟨1851562500,1875000000,1800781250,1812500000,1835205078,2073730468,2158691406,2171386718,1919921875,1900024414,1955200195⟩)
        (⟨0,0,0,0,-157226563,189819335,124877929,146606445,-187194825,-57403565,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855651854,2058227539,2124877929,2146606445,1949981689,1890472412,1908416748⟩)
        (⟨0,0,0,0,-157226563,194488525,136840820,142903010,-143276215,-100082398,-13458252⟩, ⟨1867187500,1890625000,1824218750,1835937500,1855857848,2064407348,2136840820,2147827148,1930145263,1910293579,1956512450⟩)
        (⟨0,0,0,0,-134765625,148757934,81924438,124450683,-267269135,40523409,125518798⟩, ⟨1812500000,1976562500,1812500000,1894531250,1876014709,2040206909,2081924438,2124450683,1998168945,1860363006,1806072234⟩)
        (⟨0,0,0,0,-134765625,153686522,92895507,123901367,-219177247,-219375,82608182⟩, ⟨1835937500,1953125000,1824218750,1882812500,1876159667,2044555664,2092895507,2123901367,1979095458,1880828857,1860473632⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,118591308,56640625,102539062,-251434327,54260253,127807617⟩, ⟨1828125000,1992187500,1835937500,1917968750,1896697997,2031799316,2056640625,2102539062,2008239746,1870300292,1804931640⟩)
        (⟨0,0,0,0,-112304688,123519897,71655273,101684570,-203861237,14439284,84350585⟩, ⟨1851562500,1968750000,1847656250,1906250000,1896842956,2036148071,2071655273,2101684570,1989089965,1890811920,1858844756⟩)
        (⟨0,0,0,0,-134765625,159133910,103332519,123718261,-171161652,-41809083,36971161⟩, ⟨1859375000,1929687500,1835937500,1871093750,1876319885,2049362182,2103332519,2123718261,1960021972,1900726318,1909519195⟩)
        (⟨0,0,0,0,-134765625,164155883,114379882,121060727,-127548219,-84411622,-9887696⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876495361,2054626464,2114379882,2123901367,1940307617,1920501708,1957305908⟩)
        (⟨0,0,0,0,-112304688,127929687,81176757,100463867,-156814576,-26672364,39694717⟩, ⟨1875000000,1945312500,1859375000,1894531250,1896972655,2040039062,2081176757,2100463867,1969940185,1910888671,1909698486⟩)
        (⟨0,0,0,0,-112304688,132858276,91308593,98372065,-112239838,-69198609,-6866456⟩, ⟨1898437500,1921875000,1871093750,1882812500,1897117614,2044387817,2091308593,2099609375,1950408935,1930648803,1957580565⟩)
        (⟨0,0,0,0,-179687500,223928832,163898913,158039538,-116210938,-159423829,-67138672⟩, ⟨1875000000,1851562500,1812500000,1800781250,1835205078,2073730468,2171386718,2158691406,1900024414,1919921875,2003906249⟩)
        (⟨0,0,0,0,-179687500,219985961,168488718,145812988,-73455812,-203647614,-116424561⟩, ⟨1898437500,1828125000,1824218750,1789062500,1834968566,2066635131,2169128417,2145812988,1880157470,1939804077,2052520751⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,136840820,-100082398,-143276215,-62683106⟩, ⟨1890625000,1867187500,1835937500,1824218750,1855857848,2064407348,2147827148,2136840820,1910293579,1930145263,2004867553⟩)
        (⟨0,0,0,0,-157226563,189819335,146606445,124877929,-57403565,-187194825,-111633301⟩, ⟨1914062500,1843750000,1847656250,1812500000,1855651854,2058227539,2146606445,2124877929,1890472412,1949981689,2053131103⟩)
        (⟨0,0,0,0,-179687500,212463378,167236328,133544921,-30607611,-249603272,-166717530⟩, ⟨1921875000,1804687500,1835937500,1777343750,1834747314,2059997558,2167236328,2133544921,1860305786,1959106445,2097900390⟩)
        (⟨0,0,0,0,-179687500,205459594,165710449,121887207,10135173,-299648285,-217521668⟩, ⟨1945312500,1781250000,1847656250,1765625000,1834541320,2053817749,2165710449,2121887207,1840259552,1978027343,2138687133⟩)
        (⟨0,0,0,0,-157226563,183334350,145751953,113525390,-15235007,-234424592,-162025452⟩, ⟨1937500000,1820312500,1859375000,1800781250,1855461120,2052505493,2145751953,2113525390,1870586395,1969100952,2096649169⟩)
        (⟨0,0,0,0,-157226563,177368164,145263671,102783203,25507778,-283493043,-215728760⟩, ⟨1960937500,1796875000,1871093750,1789062500,1855285644,2047241210,2145263671,2102783203,1850509643,1988098144,2138061522⟩)
        (⟨0,0,0,0,-134765625,164155883,121060727,114379882,-84411622,-127548219,-58776856⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876495361,2054626464,2123901367,2114379882,1920501708,1940307617,2005310058⟩)
        (⟨0,0,0,0,-134765625,159133910,123718261,103332519,-41809083,-171161652,-107749939⟩, ⟨1929687500,1859375000,1871093750,1835937500,1876319885,2049362182,2123718261,2103332519,1900726318,1960021972,2053222656⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132858276,98372065,91308593,-69198609,-112239838,-55419922⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897117614,2044387817,2099609375,2091308593,1930648803,1950408935,2005233764⟩)
        (⟨0,0,0,0,-112304688,127929687,100463867,81176757,-26672364,-156814576,-104431153⟩, ⟨1945312500,1875000000,1894531250,1859375000,1896972655,2040039062,2100463867,2081176757,1910888671,1969940185,2051544188⟩)
        (⟨0,0,0,0,-134765625,153686522,123901367,92895507,-219375,-219177247,-157836915⟩, ⟨1953125000,1835937500,1882812500,1824218750,1876159667,2044555664,2123901367,2092895507,1880828857,1979095458,2095428466⟩)
        (⟨0,0,0,0,-134765625,148757934,124450683,81924438,40523409,-267269135,-214118958⟩, ⟨1976562500,1812500000,1894531250,1812500000,1876014709,2040206909,2124450683,2081924438,1860363006,1998168945,2137466430⟩)
        lrZ
        (⟨0,0,0,0,-112304688,118591308,102539062,56640625,54260253,-251434327,-211914063⟩, ⟨1992187500,1828125000,1917968750,1835937500,1896697997,2031799316,2102539062,2056640625,1870300292,2008239746,2136901854⟩)
        (⟨0,0,0,0,-179687500,198974608,164550781,109619140,50520987,-349761964,-276062012⟩, ⟨1968750000,1757812500,1859375000,1753906250,1834350585,2048095703,2164550781,2109619140,1819732666,1996948242,2179443358⟩)
        lrZ)
      (BinTree.of8
        (⟨0,0,0,0,-157226563,171401977,145141601,89523315,65856933,-332633973,-273826600⟩, ⟨1984375000,1773437500,1882812500,1777343750,1855110167,2041976928,2145141601,2089523315,1829639434,2007095336,2179443359⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,141754149,123535156,63476562,79437255,-316116334,-270996094⟩, ⟨2000000000,1789062500,1906250000,1800781250,1875808715,2034027099,2123535156,2063476562,1839630126,2017242431,2179473876⟩)
        lrZ)))))
      (.node (.node (.node lrZ16
      (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-22460938,-34370423,-61492920,-9063721,-236274720,143924712,169952392⟩, ⟨1867187500,2078125000,1917968750,2023437500,1978481292,1969673156,1938507080,1990936279,2066261291,1890441894,1752693175⟩)
        (⟨0,0,0,0,-89843750,80383300,28854370,76614379,-235488892,67855834,129524230⟩, ⟨1843750000,2007812500,1859375000,1941406250,1917144775,2016296386,2028854370,2076614379,2018177032,1880321502,1804424285⟩))))
      (.node (.node (BinTree.of8
        (⟨0,0,0,0,-89843750,92834472,46875000,79101562,-188751222,28259277,86059570⟩, ⟨1867187500,1984375000,1871093750,1929687500,1917510986,2027282714,2046875000,2079101562,1999084472,1900695800,1857177734⟩)
        (⟨0,0,0,0,-67382813,44250488,2868652,47912597,-219329835,81665039,131011962⟩, ⟨1859375000,2023437500,1882812500,1964843750,1937652587,2002624511,2002868652,2047912597,2028152465,1890380859,1804046630⟩)
        (⟨0,0,0,0,-67382813,55404663,19424438,52352905,-173591614,41656493,87303161⟩, ⟨1882812500,2000000000,1894531250,1953125000,1937980651,2012466430,2019424438,2052352905,2008983612,1910663604,1856143950⟩)
        (⟨0,0,0,0,-89843750,96206664,58410644,76843261,-142406464,-12358786,41900634⟩, ⟨1890625000,1960937500,1882812500,1917968750,1917610168,2030258178,2058410644,2076843261,1979858398,1920978546,1909297942⟩)
        (⟨0,0,0,0,-89843750,100097655,67626953,74837023,-97351075,-54443360,-4394532⟩, ⟨1914062500,1937500000,1894531250,1906250000,1917724609,2033691406,2067626953,2074951171,1960449218,1940734863,1957336425⟩)
        (⟨0,0,0,0,-67382813,63964843,34179687,52856445,-128067018,1434326,43029785⟩, ⟨1906250000,1976562500,1906250000,1941406250,1938232421,2020019531,2034179687,2052856445,1989776611,1930816650,1907104492⟩)
        (⟨0,0,0,0,-67382813,66818237,43334960,49926757,-82904816,-40145875,-2475960⟩, ⟨1929687500,1953125000,1917968750,1929687500,1938316344,2022537231,2043334960,2049926757,1970428466,1950759887,1956573485⟩)
        (⟨0,0,0,0,-44921875,10192870,-21667481,21316528,-204086304,94875335,130439758⟩, ⟨1875000000,2039062500,1906250000,1988281250,1958221435,1990783691,1978332519,2021316528,2037738800,1900505065,1804306029⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,20050048,-6225586,24780273,-158218385,55084228,88317871⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958511352,1999481201,1993774414,2024780273,2018798828,1920669555,1855300903⟩)
        (⟨0,0,0,0,-22460938,-22827149,-45043946,-3784180,-189788819,106018066,129394531⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978820800,1979858398,1954956054,1996215820,2047485351,1910736083,1804901123⟩)
        (⟨0,0,0,0,-22460938,-13618470,-30670167,-823975,-144187928,67203521,87432861⟩, ⟨1914062500,2031250000,1941406250,2000000000,1979091643,1987983703,1969329833,1999176025,2028530120,1930770874,1855278014⟩)
        (⟨0,0,0,0,-44921875,-9338379,-21179200,-8117676,-113800049,-27465821,-3204346⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958709716,1991760253,1978820800,1991882324,1980087280,1940673828,1902130126⟩)
        (⟨0,0,0,0,-89843750,100097655,74837023,67626953,-54443360,-97351075,-52612305⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917724609,2033691406,2074951171,2067626953,1940734863,1960449218,2004638671⟩)
        (⟨0,0,0,0,-89843750,96206664,76843261,58410644,-12358786,-142406464,-102027894⟩, ⟨1960937500,1890625000,1917968750,1882812500,1917610168,2030258178,2076843261,2058410644,1920978546,1979858398,2049758911⟩)
        (⟨0,0,0,0,-67382813,66818237,49926757,43334960,-40145875,-82904816,-50422669⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938316344,2022537231,2049926757,2043334960,1950759887,1970428466,2003524780⟩)
        lrZ))
      (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-89843750,80383300,76614379,28854370,67855834,-235488892,-209114075⟩, ⟨2007812500,1843750000,1941406250,1859375000,1917144775,2016296386,2076614379,2028854370,1880321502,2018177032,2135517120⟩)
        (⟨0,0,0,0,-67382813,55404663,52352905,19424438,41656493,-173591614,-153182984⟩, ⟨2000000000,1882812500,1953125000,1894531250,1937980651,2012466430,2052352905,2019424438,1910663604,2008983612,2091304779⟩)
        (⟨0,0,0,0,-67382813,44250488,47912597,2868652,81665039,-219329835,-206359864⟩, ⟨2023437500,1859375000,1964843750,1882812500,1937652587,2002624511,2047912597,2002868652,1890380859,2028152465,2134170531⟩)
        (⟨0,0,0,0,-44921875,-9338379,-8117676,-21179200,-27465821,-113800049,-100036622⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958709716,1991760253,1991882324,1978820800,1940673828,1980087280,1996871948⟩)
        (⟨0,0,0,0,-44921875,20050048,24780273,-6225586,55084228,-158218385,-150848389⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958511352,1999481201,2024780273,1993774414,1920669555,2018798828,2089080810⟩)
        (⟨0,0,0,0,-44921875,10192870,21316528,-21667481,94875335,-204086304,-202850342⟩, ⟨2039062500,1875000000,1988281250,1906250000,1958221435,1990783691,2021316528,1978332519,1900505065,2037738800,2130237579⟩)
        (⟨0,0,0,0,-22460938,-13618470,-823975,-30670167,67203521,-144187928,-147720337⟩, ⟨2031250000,1914062500,2000000000,1941406250,1979091643,1987983703,1999176025,1969329833,1930770874,2028530120,2085617065⟩))
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-22827149,-3784180,-45043946,106018066,-189788819,-199523926⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978820800,1979858398,1996215820,1954956054,1910736083,2047485351,2126708983⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ))))
      (.node (.node (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-22460938,-34370423,-9063721,-61492920,143924712,-236274720,-252914429⟩, ⟨2078125000,1867187500,2023437500,1917968750,1978481292,1969673156,1990936279,1938507080,1890441894,2066261291,2166427612⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,0,-99243165,-102783204,-69580079,-175231934,72814941,78002929⟩, ⟨1906250000,2046875000,1953125000,2023437500,1999206542,1948852539,1897216796,1930419921,2037170410,1920471191,1799499511⟩)
        (⟨0,0,0,0,0,-81604004,-74523926,-64147950,-86059571,-4425049,-6286622⟩, ⟨1953125000,2000000000,1976562500,2000000000,1999725341,1964416503,1925476074,1935852050,1999267578,1960556030,1899215698⟩)
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        (⟨0,0,0,0,0,-99243165,-69580079,-102783204,72814941,-175231934,-198730469⟩, ⟨2046875000,1906250000,2023437500,1953125000,1999206542,1948852539,1930419921,1897216796,1920471191,2037170410,2070495605⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))
      lrZ32)))

private theorem check_hull_6 : allPow2 8 0 (fun i => !(6 < killRound i) || boxInHull (boxAt i) hull_6) = true := by decide

private theorem check_lr_6 : allPow2 8 0 (fun i => !(6 < killRound i) || btGet lrZ lrTbl_6 8 i == computeLR (boxAt i) hull_6) = true := by decide

private theorem check_kills_6 : allPow2 8 0 (fun i => !(killRound i == 7) || checkKilledAt 6 hull_6 lrTbl_6 i) = true := by decide

def hull_7 : List Pt32 := [(-16, -10), (-14, -10), (4, -8), (4, 8), (-14, 10), (-16, 10)]

def lrTbl_7 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node lrZ64
      (.node (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,198974608,110839843,164550781,-349761964,50520987,162597656⟩, ⟨1757812500,1968750000,1753906250,1859375000,1834350585,2048095703,2110839843,2164550781,1996948242,1819732666,1752227783⟩)
        lrZ
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,205459594,121887207,165710449,-299648285,10135173,120817323⟩, ⟨1781250000,1945312500,1765625000,1847656250,1834541320,2053817749,2121887207,2165710449,1978027343,1840606689,1810253142⟩)
        (⟨0,0,0,0,-179687500,212463378,133544921,167236328,-249603272,-30607611,75675495⟩, ⟨1804687500,1921875000,1777343750,1835937500,1834747314,2059997558,2133544921,2167236328,1959106445,1860351562,1858825683⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,177368164,102783203,145263671,-283493043,25507778,123291015⟩, ⟨1796875000,1960937500,1789062500,1871093750,1855285644,2047241210,2102783203,2145263671,1988098144,1850509643,1807846069⟩)
        (⟨0,0,0,0,-157226563,183334350,113525390,145751953,-234424592,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855461120,2052505493,2113525390,2145751953,1969100952,1870712280,1860839843⟩)
        (⟨0,0,0,0,-179687500,219985961,145812988,168488718,-201187134,-73455812,30038475⟩, ⟨1828125000,1898437500,1789062500,1824218750,1834968566,2066635131,2145812988,2169128417,1939804077,1880157470,1906753539⟩)
        (⟨0,0,0,0,-179687500,223928832,158039538,163898913,-158813478,-116210938,-17578125⟩, ⟨1851562500,1875000000,1800781250,1812500000,1835205078,2073730468,2158691406,2171386718,1919921875,1900024414,1955200195⟩)
        (⟨0,0,0,0,-157226563,189819335,124877929,146606445,-185424806,-57403565,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855651854,2058227539,2124877929,2146606445,1949981689,1890472412,1908416748⟩)
        (⟨0,0,0,0,-157226563,194488525,136840820,142903010,-142608643,-100082398,-13458252⟩, ⟨1867187500,1890625000,1824218750,1835937500,1855857848,2064407348,2136840820,2147827148,1930145263,1910293579,1956512450⟩)
        (⟨0,0,0,0,-134765625,148757934,83068847,124450683,-267269135,40523409,125518798⟩, ⟨1812500000,1976562500,1812500000,1894531250,1876014709,2040206909,2083068847,2124450683,1998168945,1860363006,1806072234⟩)
        (⟨0,0,0,0,-134765625,153686522,92895507,123901367,-219177247,-219375,82608182⟩, ⟨1835937500,1953125000,1824218750,1882812500,1876159667,2044555664,2092895507,2123901367,1979095458,1881011962,1861145019⟩))))
      (.node (.node (BinTree.of8
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,159133910,103332519,123718261,-171154023,-41809083,36971161⟩, ⟨1859375000,1929687500,1835937500,1871093750,1876319885,2049362182,2103332519,2123718261,1960021972,1900726318,1909561156⟩)
        (⟨0,0,0,0,-134765625,164155883,114379882,121060727,-126861573,-84411622,-9887696⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876495361,2054626464,2114379882,2123901367,1940307617,1920501708,1957305908⟩)
        lrZ
        (⟨0,0,0,0,-112304688,132858276,91308593,98372065,-111572266,-69198609,-6866456⟩, ⟨1898437500,1921875000,1871093750,1882812500,1897117614,2044387817,2091308593,2099609375,1950408935,1930648803,1957580565⟩)
        (⟨0,0,0,0,-179687500,223928832,163898913,158039538,-116210938,-158813478,-67138672⟩, ⟨1875000000,1851562500,1812500000,1800781250,1835205078,2073730468,2171386718,2158691406,1900024414,1919921875,2003906249⟩)
        (⟨0,0,0,0,-179687500,219985961,168488718,145812988,-73455812,-201187134,-116424561⟩, ⟨1898437500,1828125000,1824218750,1789062500,1834968566,2066635131,2169128417,2145812988,1880157470,1939804077,2052520751⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,136840820,-100082398,-142608643,-62683106⟩, ⟨1890625000,1867187500,1835937500,1824218750,1855857848,2064407348,2147827148,2136840820,1910293579,1930145263,2004867553⟩)
        lrZ
        (⟨0,0,0,0,-179687500,212463378,167236328,133544921,-30607611,-249603272,-165161133⟩, ⟨1921875000,1804687500,1835937500,1777343750,1834747314,2059997558,2167236328,2133544921,1860351562,1959106445,2097900390⟩)
        (⟨0,0,0,0,-179687500,205459594,165710449,121887207,10135173,-299648285,-216743470⟩, ⟨1945312500,1781250000,1847656250,1765625000,1834541320,2053817749,2165710449,2121887207,1840606689,1978027343,2138687133⟩)
        (⟨0,0,0,0,-157226563,183334350,145751953,113525390,-15235007,-234424592,-160034180⟩, ⟨1937500000,1820312500,1859375000,1800781250,1855461120,2052505493,2145751953,2113525390,1870712280,1969100952,2096649169⟩)
        (⟨0,0,0,0,-157226563,177368164,145263671,102783203,25507778,-283493043,-215728760⟩, ⟨1960937500,1796875000,1871093750,1789062500,1855285644,2047241210,2145263671,2102783203,1850509643,1988098144,2138061522⟩)
        (⟨0,0,0,0,-134765625,164155883,121060727,114379882,-84411622,-126861573,-58776856⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876495361,2054626464,2123901367,2114379882,1920501708,1940307617,2005310058⟩)
        (⟨0,0,0,0,-134765625,159133910,123718261,103332519,-41809083,-171154023,-107391358⟩, ⟨1929687500,1859375000,1871093750,1835937500,1876319885,2049362182,2123718261,2103332519,1900726318,1960021972,2053222656⟩)))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132858276,98372065,91308593,-69198609,-111572266,-55419922⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897117614,2044387817,2099609375,2091308593,1930648803,1950408935,2005233764⟩)
        (⟨0,0,0,0,-112304688,127929687,100463867,81176757,-26672364,-156814576,-103698731⟩, ⟨1945312500,1875000000,1894531250,1859375000,1896972655,2040039062,2100463867,2081176757,1910919189,1969940185,2051544188⟩)
        lrZ
        (⟨0,0,0,0,-134765625,148757934,124450683,83068847,40523409,-267269135,-214118958⟩, ⟨1976562500,1812500000,1894531250,1812500000,1876014709,2040206909,2124450683,2083068847,1860363006,1998168945,2137466430⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,198974608,164550781,110839843,50520987,-349761964,-276062012⟩, ⟨1968750000,1757812500,1859375000,1753906250,1834350585,2048095703,2164550781,2110839843,1819732666,1996948242,2179443358⟩)
        lrZ)
      lrZ8))))
      (.node (.node lrZ32
      (.node (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-67382813,44250488,2868652,47912597,-218185426,81665039,132293701⟩, ⟨1859375000,2023437500,1882812500,1964843750,1937652587,2002624511,2002868652,2047912597,2028152465,1890426635,1804550170⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,-89843750,100097655,67626953,74837023,-96740724,-54443360,-4394532⟩, ⟨1914062500,1937500000,1894531250,1906250000,1917724609,2033691406,2067626953,2074951171,1960449218,1940734863,1957336425⟩)
        lrZ
        (⟨0,0,0,0,-67382813,66818237,43334960,49926757,-82904816,-40145875,-2475960⟩, ⟨1929687500,1953125000,1917968750,1929687500,1938316344,2022537231,2043334960,2049926757,1970428466,1950759887,1956573485⟩)
        (⟨0,0,0,0,-44921875,10192870,-21316529,21316528,-203098298,94875335,130439758⟩, ⟨1875000000,2039062500,1906250000,1988281250,1958221435,1990783691,1978683471,2021316528,2037738800,1900615692,1805309295⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,20050048,-6225586,24780273,-157501222,55267333,88317871⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958511352,1999481201,1993774414,2024780273,2018798828,1920715332,1855743408⟩)
        (⟨0,0,0,0,-22460938,-21789551,-43701172,-3173829,-189392091,106018066,129760742⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978851317,1980773925,1956298828,1996826171,2047485351,1910827636,1805847167⟩)
        lrZ
        (⟨0,0,0,0,-44921875,-9338379,-21179200,-8117676,-113418580,-27465821,-2777100⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958709716,1991760253,1978820800,1991882324,1980087280,1940689086,1902297973⟩)
        (⟨0,0,0,0,-89843750,100097655,74837023,67626953,-54443360,-96740724,-52612305⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917724609,2033691406,2074951171,2067626953,1940734863,1960449218,2004638671⟩)
        (⟨0,0,0,0,-89843750,96206664,76843261,58410644,-12358786,-142406464,-102027894⟩, ⟨1960937500,1890625000,1917968750,1882812500,1917610168,2030258178,2076843261,2058410644,1920986175,1979858398,2049758911⟩)
        (⟨0,0,0,0,-67382813,66818237,49926757,43334960,-40145875,-82904816,-50354004⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938316344,2022537231,2049926757,2043334960,1950759887,1970428466,2003524780⟩)
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-67382813,44250488,47912597,2868652,81665039,-218185426,-205718995⟩, ⟨2023437500,1859375000,1964843750,1882812500,1937652587,2002624511,2047912597,2002868652,1890426635,2028152465,2134811400⟩)
        (⟨0,0,0,0,-44921875,-9338379,-8117676,-21179200,-27465821,-113418580,-99822999⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958709716,1991760253,1991882324,1978820800,1940689086,1980087280,1997085571⟩)
        (⟨0,0,0,0,-44921875,20050048,24780273,-6225586,55267333,-157501222,-150329590⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958511352,1999481201,2024780273,1993774414,1920715332,2018798828,2089080810⟩)
        (⟨0,0,0,0,-44921875,10192870,21316528,-21316529,94875335,-203098298,-201728821⟩, ⟨2039062500,1875000000,1988281250,1906250000,1958221435,1990783691,2021316528,1978683471,1900615692,2037738800,2130237579⟩)
        lrZ)
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-21789551,-3173829,-43701172,106018066,-189392091,-198364258⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978851317,1980773925,1996826171,1956298828,1910827636,2047485351,2126892089⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ))))
      (.node (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,0,-99243165,-102783204,-69091797,-175231934,73791503,79223632⟩, ⟨1906250000,2046875000,1953125000,2023437500,1999206542,1948852539,1897216796,1930908203,2037292480,1920471191,1799499511⟩)
        (⟨0,0,0,0,0,-81604004,-74523926,-64147950,-86059571,-4043580,-6072999⟩, ⟨1953125000,2000000000,1976562500,2000000000,1999725341,1964416503,1925476074,1935852050,1999282836,1960556030,1899429321⟩)
        lrZ
        lrZ
        lrZ))
      (.node (BinTree.of8
        (⟨0,0,0,0,0,-99243165,-69091797,-102783204,73791503,-175231934,-198364258⟩, ⟨2046875000,1906250000,2023437500,1953125000,1999206542,1948852539,1930908203,1897216796,1920471191,2037292480,2071594238⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))
      lrZ32)))

private theorem check_hull_7 : allPow2 8 0 (fun i => !(7 < killRound i) || boxInHull (boxAt i) hull_7) = true := by decide

private theorem check_lr_7 : allPow2 8 0 (fun i => !(7 < killRound i) || btGet lrZ lrTbl_7 8 i == computeLR (boxAt i) hull_7) = true := by decide

private theorem check_kills_7 : allPow2 8 0 (fun i => !(killRound i == 8) || checkKilledAt 7 hull_7 lrTbl_7 i) = true := by decide

def hull_8 : List Pt32 := [(-16, -8), (0, -8), (0, 8), (-16, 8)]

def lrTbl_8 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node lrZ64
      (.node (.node lrZ16
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-179687500,217236327,133361816,175129191,-296310425,10135173,120817323⟩, ⟨1781250000,1945312500,1765625000,1847656250,1834960937,2066406250,2133361816,2179748535,1978885596,1840957641,1813735961⟩)
        (⟨0,0,0,0,-179687500,220359496,142935269,172232144,-246459962,-30607611,75675495⟩, ⟨1804687500,1921875000,1777343750,1835937500,1835205078,2073730468,2146728515,2182128906,1959492872,1860900878,1862854003⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,187744140,110839843,154133288,-280944825,25507778,124531263⟩, ⟨1796875000,1960937500,1789062500,1871093750,1855590819,2056396484,2110839843,2155517578,1988830566,1851013183,1811950683⟩)
        (⟨0,0,0,0,-157226563,190919189,121939366,151236241,-232009888,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855804442,2062805175,2123229980,2156921386,1969555338,1871078491,1863449096⟩)
        (⟨0,0,0,0,-179687500,222590331,150910593,168488718,-200027466,-71707368,30038475⟩, ⟨1828125000,1898437500,1789062500,1824218750,1835335693,2077648925,2160217285,2177857943,1940060569,1880874633,1912246703⟩)
        (⟨0,0,0,0,-179687500,223928832,158039538,163898913,-156250001,-113164097,-16093737⟩, ⟨1851562500,1875000000,1800781250,1812500000,1835362243,2078445434,2166995415,2172854790,1920588687,1900878906,1961914062⟩)
        (⟨0,0,0,0,-157226563,193150024,129914690,147492815,-184326173,-56334764,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855976256,2067959594,2135742187,2154795300,1950123035,1890991210,1912353515⟩)
        (⟨0,0,0,0,-157226563,194488525,137043635,142903010,-140792847,-97791494,-12379798⟩, ⟨1867187500,1890625000,1824218750,1835937500,1856002807,2068756103,2143932771,2149792146,1930651153,1910934448,1961532592⟩)
        (⟨0,0,0,0,-134765625,155761718,88195800,131408691,-265426636,40523409,127750010⟩, ⟨1812500000,1976562500,1812500000,1894531250,1876220703,2046386718,2088195800,2131408691,1998672485,1860763549,1809310912⟩)
        (⟨0,0,0,0,-134765625,160586547,99609375,129393959,-217407228,-219375,82608182⟩, ⟨1835937500,1953125000,1824218750,1882812500,1876403808,2051879882,2099609375,2131835937,1979578226,1881225585,1863769531⟩))))
      (.node (.node (BinTree.of8
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,162817382,108072408,125650533,-169540406,-41319133,36971161⟩, ⟨1859375000,1929687500,1835937500,1871093750,1876586914,2057373046,2111145019,2131161842,1960145923,1901077270,1912185668⟩)
        (⟨0,0,0,0,-134765625,164155883,115201352,121060727,-125671388,-82775861,-9161051⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876625671,2058535766,2120299313,2126158688,1940674041,1920959472,1960876464⟩)
        lrZ
        (⟨0,0,0,0,-112304688,132930908,92512690,98372065,-110885621,-68117202,-6437495⟩, ⟨1898437500,1921875000,1871093750,1882812500,1897230834,2047784423,2096095041,2101954416,1950657350,1930953979,1959945678⟩)
        (⟨0,0,0,0,-179687500,223928832,163898913,158039538,-113164097,-156250001,-62968737⟩, ⟨1875000000,1851562500,1812500000,1800781250,1835362243,2078445434,2172854790,2166995415,1900878906,1920588687,2009947509⟩)
        (⟨0,0,0,0,-179687500,222590331,168488718,150910593,-71707368,-200027466,-111175538⟩, ⟨1898437500,1828125000,1824218750,1789062500,1835335693,2077648925,2177857943,2160217285,1880874633,1940060569,2055358548⟩))
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,137043635,-97791494,-140792847,-59254798⟩, ⟨1890625000,1867187500,1835937500,1824218750,1856002807,2068756103,2149792146,2143932771,1910934448,1930651153,2009454815⟩)
        lrZ
        (⟨0,0,0,0,-179687500,220359496,172232144,142935269,-30607611,-246459962,-161499024⟩, ⟨1921875000,1804687500,1835937500,1777343750,1835205078,2073730468,2182128906,2146728515,1860900878,1959492872,2100444654⟩)
        (⟨0,0,0,0,-179687500,217236327,175129191,133361816,10135173,-296310425,-211578370⟩, ⟨1945312500,1781250000,1847656250,1765625000,1834960937,2066406250,2179748535,2133361816,1840957641,1978885596,2145205829⟩)
        (⟨0,0,0,0,-157226563,190919189,151236241,121939366,-15235007,-232009888,-157745362⟩, ⟨1937500000,1820312500,1859375000,1800781250,1855804442,2062805175,2156921386,2123229980,1871078491,1969555338,2099951960⟩)
        (⟨0,0,0,0,-157226563,187744140,154133288,110839843,25507778,-280944825,-211547852⟩, ⟨1960937500,1796875000,1871093750,1789062500,1855590819,2056396484,2155517578,2110839843,1851013183,1988830566,2144348144⟩)
        (⟨0,0,0,0,-134765625,164155883,121060727,115201352,-82775861,-125671388,-56036051⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876625671,2058535766,2126158688,2120299313,1920959472,1940674041,2008637187⟩)
        lrZ))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132930908,98372065,92512690,-68117202,-110885621,-53312495⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897230834,2047784423,2101954416,2096095041,1930953979,1950657350,2007494628⟩)
        (⟨0,0,0,0,-112304688,131592407,102961870,85383745,-26660472,-155700685,-102294922⟩, ⟨1945312500,1875000000,1894531250,1859375000,1897155761,2045532226,2106201171,2086425781,1911132812,1970129231,2052905667⟩)
        lrZ
        (⟨0,0,0,0,-134765625,155761718,131408691,88195800,40523409,-265426636,-210845948⟩, ⟨1976562500,1812500000,1894531250,1812500000,1876220703,2046386718,2131408691,2088195800,1860763549,1998672485,2141860961⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))))
      (.node (.node lrZ32
      (.node (.node (BinTree.of8
        lrZ
        (⟨0,0,0,0,-67382813,47363281,5615234,51025390,-217956544,82946777,132934570⟩, ⟨1859375000,2023437500,1882812500,1964843750,1937744140,2005371093,2005615234,2051025390,2028381347,1890563964,1805603027⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,-89843750,100813598,68977648,74837023,-96435548,-53815514,-4209132⟩, ⟨1914062500,1937500000,1894531250,1906250000,1917818298,2036502075,2071289062,2077179329,1960601079,1940917968,1958740234⟩)
        lrZ
        (⟨0,0,0,0,-67382813,67803955,44596227,50455602,-82595826,-39870800,-2475960⟩, ⟨1929687500,1953125000,1917968750,1929687500,1938385009,2024597167,2045349121,2051833429,1970505230,1950851440,1957260131⟩)
        (⟨0,0,0,0,-44921875,12268065,-19592286,23498535,-202957154,95687865,131378173⟩, ⟨1875000000,2039062500,1906250000,1988281250,1958282470,1992614746,1980407714,2023498535,2037918090,1900680541,1805770873⟩))
      (BinTree.of8
        (⟨0,0,0,0,-44921875,21606444,-4882813,26367187,-157470704,55786132,88867187⟩, ⟨1898437500,2015625000,1917968750,1976562500,1958557128,2000854492,1995117187,2026367187,2018920898,1920776367,1856201171⟩)
        (⟨0,0,0,0,-22460938,-20751954,-42968750,-1953125,-188964845,106689453,130371093⟩, ⟨1890625000,2054687500,1929687500,2011718750,1978881835,1981689453,1957031250,1998046875,2047607421,1910888671,1806152343⟩)
        lrZ
        (⟨0,0,0,0,-44921875,-8300782,-20263672,-7080079,-113342286,-27038575,-2563477⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958740234,1992675781,1979736328,1992919921,1980163574,1940734863,1902648925⟩)
        (⟨0,0,0,0,-89843750,100813598,74837023,68977648,-53815514,-96435548,-51269532⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917818298,2036502075,2077179329,2071289062,1940917968,1960601079,2006027136⟩)
        (⟨0,0,0,0,-89843750,99475097,79426829,61584472,-12358786,-141708375,-100860596⟩, ⟨1960937500,1890625000,1917968750,1882812500,1917724609,2033691406,2080383300,2061584472,1921127319,1980056762,2051438176⟩)
        (⟨0,0,0,0,-67382813,67803955,50455602,44596227,-39870800,-82595826,-49713135⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938385009,2024597167,2051833429,2045349121,1950851440,1970505230,2004234713⟩)
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-67382813,47363281,51025390,5615234,82946777,-217956544,-204711915⟩, ⟨2023437500,1859375000,1964843750,1882812500,1937744140,2005371093,2051025390,2005615234,1890563964,2028381347,2136047362⟩)
        (⟨0,0,0,0,-44921875,-8300782,-7080079,-20263672,-27038575,-113342286,-99487305⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958740234,1992675781,1992919921,1979736328,1940734863,1980163574,1997497558⟩)
        (⟨0,0,0,0,-44921875,21606444,26367187,-4882813,55786132,-157470704,-149902344⟩, ⟨2015625000,1898437500,1976562500,1917968750,1958557128,2000854492,2026367187,1995117187,1920776367,2018920898,2089843749⟩)
        (⟨0,0,0,0,-44921875,12268065,23498535,-19592286,95687865,-202957154,-201324463⟩, ⟨2039062500,1875000000,1988281250,1906250000,1958282470,1992614746,2023498535,1980407714,1900680541,2037918090,2131423950⟩)
        lrZ)
      (BinTree.of8
        (⟨0,0,0,0,-22460938,-20751954,-1953125,-42968750,106689453,-188964845,-198242188⟩, ⟨2054687500,1890625000,2011718750,1929687500,1978881835,1981689453,1998046875,1957031250,1910888671,2047607421,2127685546⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ))))
      lrZ64))

private theorem check_hull_8 : allPow2 8 0 (fun i => !(8 < killRound i) || boxInHull (boxAt i) hull_8) = true := by decide

private theorem check_lr_8 : allPow2 8 0 (fun i => !(8 < killRound i) || btGet lrZ lrTbl_8 8 i == computeLR (boxAt i) hull_8) = true := by decide

private theorem check_kills_8 : allPow2 8 0 (fun i => !(killRound i == 9) || checkKilledAt 8 hull_8 lrTbl_8 i) = true := by decide

def hull_9 : List Pt32 := [(-14, -8), (-12, -8), (0, -4), (0, 4), (-10, 4), (-14, 2)]

def lrTbl_9 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node (.node lrZ64
      (.node (.node lrZ16
      (.node lrZ8
      (BinTree.of8
        (⟨0,0,0,0,-157226563,187796020,113117663,154133288,-279205323,25507778,124531263⟩, ⟨1796875000,1960937500,1789062500,1871093750,1855870055,2064773559,2121582031,2163089165,1988948062,1851074218,1812652587⟩)
        (⟨0,0,0,0,-157226563,190919189,121939366,151236241,-231071473,-15235007,79389434⟩, ⟨1820312500,1937500000,1800781250,1859375000,1855932006,2066632080,2129930764,2159227639,1969555338,1871627807,1867156981⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,-157226563,193150024,129914690,147492815,-183029176,-56334764,33752414⟩, ⟨1843750000,1914062500,1812500000,1847656250,1855976256,2067959594,2137217175,2154795300,1950123035,1891529285,1917170541⟩)
        (⟨0,0,0,0,-157226563,194488525,137043635,142903010,-139783681,-97791494,-12379798⟩, ⟨1867187500,1890625000,1824218750,1835937500,1856002807,2068756103,2143932771,2149792146,1930651153,1911119903,1963556377⟩)
        lrZ
        lrZ)))
      (.node (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,164155883,115201352,121060727,-124768049,-82775861,-9161051⟩, ⟨1882812500,1906250000,1847656250,1859375000,1876625671,2058535766,2120299313,2126158688,1940674041,1921142791,1962738750⟩)
        lrZ
        lrZ
        lrZ
        lrZ)
      (BinTree.of8
        (⟨0,0,0,0,-157226563,194488525,142903010,137043635,-97791494,-139783681,-59254798⟩, ⟨1890625000,1867187500,1835937500,1824218750,1856002807,2068756103,2149792146,2143932771,1911119903,1930651153,2009454815⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-134765625,164155883,121060727,115201352,-82775861,-124768049,-56036051⟩, ⟨1906250000,1882812500,1859375000,1847656250,1876625671,2058535766,2126158688,2120299313,1921142791,1940674041,2008637187⟩)
        lrZ))
      (.node (BinTree.of8
        (⟨0,0,0,0,-112304688,132930908,98372065,92512690,-68117202,-110109389,-53312495⟩, ⟨1921875000,1898437500,1882812500,1871093750,1897230834,2047784423,2101954416,2096095041,1931126100,1950657350,2007494628⟩)
        (⟨0,0,0,0,-112304688,131592407,102961870,85383745,-26660472,-152637035,-100930283⟩, ⟨1945312500,1875000000,1894531250,1859375000,1897204284,2046987915,2106957569,2089379444,1911535481,1970129231,2052905667⟩)
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ
        lrZ)
      lrZ8))))
      (.node (.node lrZ32
      (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-44921875,-7781983,-19653321,-6713868,-112884522,-26916504,-2319336⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958755493,1993133544,1980346679,1993286132,1980163574,1940795898,1903167724⟩)
        (⟨0,0,0,0,-89843750,100813598,74837023,68977648,-53815514,-95807702,-51084132⟩, ⟨1937500000,1914062500,1906250000,1894531250,1917818298,2036502075,2077179329,2071319954,1941069829,1960601079,2006027136⟩)
        lrZ
        (⟨0,0,0,0,-67382813,67803955,50455602,44596227,-39870800,-81862987,-49350960⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938388061,2024688720,2051833429,2045974054,1950973980,1970505230,2004234713⟩)
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-44921875,-4669190,-3906250,-16906739,-26818514,-112655640,-97930909⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958847045,1995880126,1996093750,1983093261,1940933227,1980239868,1998153686⟩)
        lrZ
        lrZ
        lrZ)
      lrZ8)))
      lrZ64))

private theorem check_hull_9 : allPow2 8 0 (fun i => !(9 < killRound i) || boxInHull (boxAt i) hull_9) = true := by decide

private theorem check_lr_9 : allPow2 8 0 (fun i => !(9 < killRound i) || btGet lrZ lrTbl_9 8 i == computeLR (boxAt i) hull_9) = true := by decide

private theorem check_kills_9 : allPow2 8 0 (fun i => !(killRound i == 10) || checkKilledAt 9 hull_9 lrTbl_9 i) = true := by decide

def hull_10 : List Pt32 := [(-6, 0), (-4, -4), (0, -4), (0, 4), (-4, 4), (-6, 2)]

def lrTbl_10 : BinTree (Arr11 ℤ × Arr11 ℤ) :=
  (.node lrZ128
      (.node (.node lrZ32
      (.node (.node lrZ8
      (BinTree.of8
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-44921875,-3569336,-15104269,-3385519,-110802889,-26818514,-1980768⟩, ⟨1921875000,1968750000,1929687500,1953125000,1958892822,1997253417,1985229492,1997192382,1980310434,1941192626,1906463623⟩)
        lrZ
        lrZ
        (⟨0,0,0,0,-67382813,67803955,50455602,44596227,-39870800,-81862987,-49350960⟩, ⟨1953125000,1929687500,1929687500,1917968750,1938388061,2024688720,2051833429,2045974054,1950973980,1970505230,2004234713⟩)
        lrZ))
      (.node (BinTree.of8
        lrZ
        lrZ
        lrZ
        lrZ
        (⟨0,0,0,0,-44921875,-3569336,-3385519,-15104269,-26818514,-110824585,-95733643⟩, ⟨1968750000,1921875000,1953125000,1929687500,1958892822,1997253417,1997192382,1985229492,1941177368,1980310434,1998700270⟩)
        lrZ
        lrZ
        lrZ)
      lrZ8)))
      lrZ64))

private theorem check_hull_10 : allPow2 8 0 (fun i => !(10 < killRound i) || boxInHull (boxAt i) hull_10) = true := by decide

private theorem check_lr_10 : allPow2 8 0 (fun i => !(10 < killRound i) || btGet lrZ lrTbl_10 8 i == computeLR (boxAt i) hull_10) = true := by decide

private theorem check_kills_10 : allPow2 8 0 (fun i => !(killRound i == 11) || checkKilledAt 10 hull_10 lrTbl_10 i) = true := by decide

/-! ### 6. Round Dispatch & Main Elimination Theorems (Lemma 5) -/

def roundHull : Fin 11 → List Pt32
  | 0 => hull_0 | 1 => hull_1 | 2 => hull_2 | 3 => hull_3 | 4 => hull_4
  | 5 => hull_5 | 6 => hull_6 | 7 => hull_7 | 8 => hull_8 | 9 => hull_9 | 10 => hull_10

def roundLR : Fin 11 → BinTree (Arr11 ℤ × Arr11 ℤ)
  | 0 => lrTbl_0 | 1 => lrTbl_1 | 2 => lrTbl_2 | 3 => lrTbl_3 | 4 => lrTbl_4
  | 5 => lrTbl_5 | 6 => lrTbl_6 | 7 => lrTbl_7 | 8 => lrTbl_8 | 9 => lrTbl_9 | 10 => lrTbl_10

private theorem round_hull_ok (r : Fin 11) {i : ℕ} (hi : i < 256) (halive : r.1 < killRound i) :
    boxInHull (boxAt i) (roundHull r) = true := by
  have hall : allPow2 8 0 (fun j => !(r.1 < killRound j) || boxInHull (boxAt j) (roundHull r)) = true := by
    fin_cases r
    · exact check_hull_0
    · exact check_hull_1
    · exact check_hull_2
    · exact check_hull_3
    · exact check_hull_4
    · exact check_hull_5
    · exact check_hull_6
    · exact check_hull_7
    · exact check_hull_8
    · exact check_hull_9
    · exact check_hull_10
  have h1 := (allPow2_iff 8 0 _).mp hall i (Nat.zero_le _) (by simpa using hi)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  exact h1.resolve_left (not_not.mpr halive)

private theorem round_lr_ok (r : Fin 11) {i : ℕ} (hi : i < 256) (halive : r.1 < killRound i) :
    btGet lrZ (roundLR r) 8 i = computeLR (boxAt i) (roundHull r) := by
  have hall : allPow2 8 0 (fun j => !(r.1 < killRound j) ||
      btGet lrZ (roundLR r) 8 j == computeLR (boxAt j) (roundHull r)) = true := by
    fin_cases r
    · exact check_lr_0
    · exact check_lr_1
    · exact check_lr_2
    · exact check_lr_3
    · exact check_lr_4
    · exact check_lr_5
    · exact check_lr_6
    · exact check_lr_7
    · exact check_lr_8
    · exact check_lr_9
    · exact check_lr_10
  have h1 := (allPow2_iff 8 0 _).mp hall i (Nat.zero_le _) (by simpa using hi)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h1
  exact h1.resolve_left (not_not.mpr halive)

private theorem round_kills_ok (r : Fin 11) {i : ℕ} (hi : i < 256) (hkill : killRound i = r.1 + 1) :
    checkKilledAt r.1 (roundHull r) (roundLR r) i = true := by
  have hall : allPow2 8 0 (fun j => !(killRound j == r.1 + 1) ||
      checkKilledAt r.1 (roundHull r) (roundLR r) j) = true := by
    fin_cases r
    · exact check_kills_0
    · exact check_kills_1
    · exact check_kills_2
    · exact check_kills_3
    · exact check_kills_4
    · exact check_kills_5
    · exact check_kills_6
    · exact check_kills_7
    · exact check_kills_8
    · exact check_kills_9
    · exact check_kills_10
  have h1 := (allPow2_iff 8 0 _).mp hall i (Nat.zero_le _) (by simpa using hi)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
  exact h1.resolve_left (not_not.mpr hkill)

private lemma disc_cover {z : ℂ} (hpar : ‖z‖ ^ 2 ≤ (578 : ℝ) / 961) :
    ∃ idx : ℕ, idx < 256 ∧ 0 < killRound idx ∧ (boxAt idx).mem z := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ (578 : ℝ) / 961 := by
    have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  have hre_sq : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
  have him_sq : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re]
  have hx0 : ((-32 : ℤ) : ℝ) / 32 ≤ z.re := by push_cast; nlinarith
  have hx1 : z.re ≤ ((32 : ℤ) : ℝ) / 32 := by push_cast; nlinarith
  have hy0 : ((-32 : ℤ) : ℝ) / 32 ≤ z.im := by push_cast; nlinarith
  have hy1 : z.im ≤ ((32 : ℤ) : ℝ) / 32 := by push_cast; nlinarith
  exact checkQTree_sound qTreeRoot (-32) 32 (-32) 32 check_disc_cover z hx0 hx1 hy0 hy1 hpar

private lemma parseval_r2Lim (D : JumpRadii.JumpData Erdos513.gamma0) (k : ℕ) :
    ‖D.b k (-1)‖ ^ 2 + ‖D.b k 2‖ ^ 2 ≤ (578 : ℝ) / 961 := by
  have h := D.b_parseval' k
  unfold Erdos513.gamma0 at h
  norm_num at h
  exact h

/-- **Lemma 5 (finite equal-step runs)**: no `JumpData gamma0` can contain a finite equal-step
run of length $L \ge 2$ whose left boundary satisfies $\|b_{k_0}(-1)\| \le M_{\ne}$ and whose
right boundary satisfies $\|b_{k_0+L-1}(2)\| \le M_>$. -/
theorem no_finite_equal_run (D : JumpRadii.JumpData Erdos513.gamma0)
    (k₀ L : ℕ) (hL : 2 ≤ L)
    (heq : ∀ j < L, D.m (k₀ + j) = D.m k₀)
    (hleft : ‖D.b k₀ (-1)‖ ≤ Erdos513.Mneq)
    (hright : ‖D.b (k₀ + (L - 1)) 2‖ ≤ Erdos513.Mgt) : False := by
  have hstep : ∀ j < L - 1,
      D.b (k₀ + j + 1) (-1) = D.b (k₀ + j) 2 ∧
      D.b (k₀ + j) 3 = (D.b (k₀ + j) 2) ^ 2 * D.b (k₀ + j + 1) 2 ∧
      D.b (k₀ + j + 1) (-2) = (D.b (k₀ + j) 2) ^ 2 * D.b (k₀ + j) (-1) := by
    intro j hj
    have hm : D.m (k₀ + j) = D.m (k₀ + j + 1) := by
      have h1 := heq j (by omega)
      have h2 := heq (j + 1) (by omega)
      have hidx : k₀ + j + 1 = k₀ + (j + 1) := by omega
      rw [hidx, h1, h2]
    exact D.equal_step_identities hm
  have hind : ∀ t ≤ 11, ∀ j < L - 1,
      ∃ i : ℕ, i < 256 ∧ t < killRound i ∧ (boxAt i).mem (D.b (k₀ + j) 2) := by
    intro t
    induction t with
    | zero =>
      intro _ j _
      have hpar := parseval_r2Lim D (k₀ + j)
      have hz : ‖D.b (k₀ + j) 2‖ ^ 2 ≤ (578 : ℝ) / 961 := by
        nlinarith [sq_nonneg ‖D.b (k₀ + j) (-1)‖]
      exact disc_cover hz
    | succ t ih =>
      intro ht11 j hj
      have ht_lt : t < 11 := by omega
      let r : Fin 11 := ⟨t, ht_lt⟩
      have hprev := ih (by omega)
      obtain ⟨i, hi_lt, hi_alive, hi_mem⟩ := hprev j hj
      by_cases hsurv : t + 1 < killRound i
      · exact ⟨i, hi_lt, hsurv, hi_mem⟩
      · exfalso
        have hkill : killRound i = r.1 + 1 := by dsimp [r]; omega
        have hchk := round_kills_ok r hi_lt hkill
        have hlr_i := round_lr_ok r hi_lt hi_alive
        have hwR_at : ∀ a < L - 1,
            ‖D.b (k₀ + a + 1) 2‖ ≤ Erdos513.Mgt ∨
            ∃ bw : Box32, boxInHull bw (roundHull r) = true ∧ bw.mem (D.b (k₀ + a + 1) 2) := by
          intro a ha
          by_cases hend : a + 1 = L - 1
          · left
            have hidx : k₀ + a + 1 = k₀ + (L - 1) := by omega
            rw [hidx]; exact hright
          · right
            obtain ⟨u, hu_lt, hu_al, hu_mem⟩ := hprev (a + 1) (by omega)
            have hidx : k₀ + a + 1 = k₀ + (a + 1) := by omega
            rw [hidx]
            exact ⟨boxAt u, round_hull_ok r hu_lt hu_al, hu_mem⟩
        have hwL_at : ∀ a < L - 1,
            ‖D.b (k₀ + a) (-1)‖ ≤ Erdos513.Mneq ∨
            ∃ bw : Box32, boxInHull bw (roundHull r) = true ∧ bw.mem (D.b (k₀ + a) (-1)) := by
          intro a ha
          by_cases hst : a = 0
          · left; subst hst; simpa using hleft
          · right
            have hprev_eq := (hstep (a - 1) (by omega)).1
            have hidx : k₀ + (a - 1) + 1 = k₀ + a := by omega
            rw [hidx] at hprev_eq
            rw [hprev_eq]
            obtain ⟨u, hu_lt, hu_al, hu_mem⟩ := hprev (a - 1) (by omega)
            exact ⟨boxAt u, round_hull_ok r hu_lt hu_al, hu_mem⟩
        unfold checkKilledAt at hchk
        dsimp only at hchk
        split_ifs at hchk with hside
        · simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨hp5, hedges⟩
          by_cases hj0 : j = 0
          · subst hj0
            have hs0 := hstep 0 hj
            have hpar0 : ‖D.b k₀ 2‖ ^ 2 ≤ (578 : ℝ) / 961 := by
              have := parseval_r2Lim D k₀
              nlinarith [sq_nonneg ‖D.b k₀ (-1)‖]
            exact checkP5R_contradiction (D.b_dual k₀) (D.b_zero k₀) (D.b_one k₀)
              hleft (by simpa using hi_mem) hpar0 (by simpa using hs0.2.1)
              (by simpa using hwR_at 0 hj) hp5
          · obtain ⟨u, hu_lt, hu_al, hu_mem⟩ := hprev (j - 1) (by omega)
            have hedge_u := (allPow2_iff 8 0 _).mp hedges u (Nat.zero_le _) (by simpa using hu_lt)
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hedge_u
            have hedge_ok := hedge_u.resolve_left (not_not.mpr hu_al)
            rw [round_lr_ok r hu_lt hu_al, hlr_i] at hedge_ok
            have hsm := hstep (j - 1) (by omega)
            have hsj := hstep j hj
            have hidx : k₀ + (j - 1) + 1 = k₀ + j := by omega
            rw [hidx] at hsm
            have hu_mem' : (boxAt u).mem (D.b (k₀ + j) (-1)) := by rw [hsm.1]; exact hu_mem
            have hcm2 : D.b (k₀ + j) (-2) = (D.b (k₀ + j) (-1)) ^ 2 * D.b (k₀ + (j - 1)) (-1) := by
              rw [hsm.1]; exact hsm.2.2
            exact edgeKilled_contradiction (D.b_dual (k₀ + j)) (D.b_zero (k₀ + j)) (D.b_one (k₀ + j))
              (parseval_r2Lim D (k₀ + j)) hu_mem' hi_mem hcm2 hsj.2.1
              (hwL_at (j - 1) (by omega)) (hwR_at j hj) hedge_ok
        · simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨hp5, hedges⟩
          by_cases hj_end : j + 1 = L - 1
          · have hsj := hstep j hj
            have hidx : k₀ + j + 1 = k₀ + (L - 1) := by omega
            rw [hidx] at hsj
            have hi_mem' : (boxAt i).mem (D.b (k₀ + (L - 1)) (-1)) := by rw [hsj.1]; exact hi_mem
            have hparL : ‖D.b (k₀ + (L - 1)) (-1)‖ ^ 2 ≤ (578 : ℝ) / 961 := by
              have := parseval_r2Lim D (k₀ + (L - 1))
              nlinarith [sq_nonneg ‖D.b (k₀ + (L - 1)) 2‖]
            have hcm2 : D.b (k₀ + (L - 1)) (-2) =
                (D.b (k₀ + (L - 1)) (-1)) ^ 2 * D.b (k₀ + j) (-1) := by
              rw [hsj.1]; exact hsj.2.2
            exact checkP5L_contradiction (D.b_dual (k₀ + (L - 1))) (D.b_zero (k₀ + (L - 1)))
              (D.b_one (k₀ + (L - 1))) hright hi_mem' hparL hcm2 (hwL_at j hj) hp5
          · obtain ⟨v, hv_lt, hv_al, hv_mem⟩ := hprev (j + 1) (by omega)
            have hedge_v := (allPow2_iff 8 0 _).mp hedges v (Nat.zero_le _) (by simpa using hv_lt)
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hedge_v
            have hedge_ok := hedge_v.resolve_left (not_not.mpr hv_al)
            rw [round_lr_ok r hv_lt hv_al, hlr_i] at hedge_ok
            have hsj := hstep j hj
            have hsp := hstep (j + 1) (by omega)
            have hidx : k₀ + (j + 1) = k₀ + j + 1 := by omega
            rw [← hidx] at hsj
            have hi_mem' : (boxAt i).mem (D.b (k₀ + (j + 1)) (-1)) := by rw [hsj.1]; exact hi_mem
            have hcm2 : D.b (k₀ + (j + 1)) (-2) =
                (D.b (k₀ + (j + 1)) (-1)) ^ 2 * D.b (k₀ + j) (-1) := by
              rw [hsj.1]; exact hsj.2.2
            exact edgeKilled_contradiction (D.b_dual (k₀ + (j + 1))) (D.b_zero (k₀ + (j + 1)))
              (D.b_one (k₀ + (j + 1))) (parseval_r2Lim D (k₀ + (j + 1))) hi_mem' hv_mem hcm2
              hsp.2.1 (hwL_at j hj) (hwR_at (j + 1) (by omega)) hedge_ok
  obtain ⟨i, hi_lt, hi_gt11, _⟩ := hind 11 le_rfl 0 (by omega)
  have hle11 := (allPow2_iff 8 0 _).mp check_killRound_le_11 i (Nat.zero_le _) (by simpa using hi_lt)
  rw [decide_eq_true_eq] at hle11
  omega

/-- **Lemma 5 (infinite equal-step runs)**: no `JumpData gamma0` can have a tail of constant
steps $m_{k_0 + j} = m_{k_0}$ for all $j \ge 0$. -/
theorem no_infinite_equal_run (D : JumpRadii.JumpData Erdos513.gamma0)
    (k₀ : ℕ) (heq : ∀ j : ℕ, D.m (k₀ + j) = D.m k₀) : False := by
  have hstep : ∀ j : ℕ,
      D.b (k₀ + j + 1) (-1) = D.b (k₀ + j) 2 ∧
      D.b (k₀ + j) 3 = (D.b (k₀ + j) 2) ^ 2 * D.b (k₀ + j + 1) 2 ∧
      D.b (k₀ + j + 1) (-2) = (D.b (k₀ + j) 2) ^ 2 * D.b (k₀ + j) (-1) := by
    intro j
    have hm : D.m (k₀ + j) = D.m (k₀ + j + 1) := by
      have h1 := heq j
      have h2 := heq (j + 1)
      have hidx : k₀ + j + 1 = k₀ + (j + 1) := by omega
      rw [hidx, h1, h2]
    exact D.equal_step_identities hm
  have hind : ∀ t ≤ 11, ∀ j : ℕ, 2 * t ≤ j →
      ∃ i : ℕ, i < 256 ∧ t < killRound i ∧ (boxAt i).mem (D.b (k₀ + j) 2) := by
    intro t
    induction t with
    | zero =>
      intro _ j _
      have hpar := parseval_r2Lim D (k₀ + j)
      have hz : ‖D.b (k₀ + j) 2‖ ^ 2 ≤ (578 : ℝ) / 961 := by
        nlinarith [sq_nonneg ‖D.b (k₀ + j) (-1)‖]
      exact disc_cover hz
    | succ t ih =>
      intro ht11 j hj
      have ht_lt : t < 11 := by omega
      let r : Fin 11 := ⟨t, ht_lt⟩
      have hprev := ih (by omega)
      obtain ⟨i, hi_lt, hi_alive, hi_mem⟩ := hprev j (by omega)
      by_cases hsurv : t + 1 < killRound i
      · exact ⟨i, hi_lt, hsurv, hi_mem⟩
      · exfalso
        have hkill : killRound i = r.1 + 1 := by dsimp [r]; omega
        have hchk := round_kills_ok r hi_lt hkill
        have hlr_i := round_lr_ok r hi_lt hi_alive
        have hwR_inf : ∀ a : ℕ, 2 * t ≤ a + 1 →
            ‖D.b (k₀ + a + 1) 2‖ ≤ Erdos513.Mgt ∨
            ∃ bw : Box32, boxInHull bw (roundHull r) = true ∧ bw.mem (D.b (k₀ + a + 1) 2) := by
          intro a ha
          right
          obtain ⟨u, hu_lt, hu_al, hu_mem⟩ := hprev (a + 1) ha
          have hidx : k₀ + a + 1 = k₀ + (a + 1) := by omega
          rw [hidx]
          exact ⟨boxAt u, round_hull_ok r hu_lt hu_al, hu_mem⟩
        have hwL_inf : ∀ a : ℕ, 2 * t + 1 ≤ a →
            ‖D.b (k₀ + a) (-1)‖ ≤ Erdos513.Mneq ∨
            ∃ bw : Box32, boxInHull bw (roundHull r) = true ∧ bw.mem (D.b (k₀ + a) (-1)) := by
          intro a ha
          right
          have hprev_eq := (hstep (a - 1)).1
          have hidx : k₀ + (a - 1) + 1 = k₀ + a := by omega
          rw [hidx] at hprev_eq
          rw [hprev_eq]
          obtain ⟨u, hu_lt, hu_al, hu_mem⟩ := hprev (a - 1) (by omega)
          exact ⟨boxAt u, round_hull_ok r hu_lt hu_al, hu_mem⟩
        unfold checkKilledAt at hchk
        dsimp only at hchk
        split_ifs at hchk with hside
        · simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨_, hedges⟩
          obtain ⟨u, hu_lt, hu_al, hu_mem⟩ := hprev (j - 1) (by omega)
          have hedge_u := (allPow2_iff 8 0 _).mp hedges u (Nat.zero_le _) (by simpa using hu_lt)
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hedge_u
          have hedge_ok := hedge_u.resolve_left (not_not.mpr hu_al)
          rw [round_lr_ok r hu_lt hu_al, hlr_i] at hedge_ok
          have hsm := hstep (j - 1)
          have hsj := hstep j
          have hidx : k₀ + (j - 1) + 1 = k₀ + j := by omega
          rw [hidx] at hsm
          have hu_mem' : (boxAt u).mem (D.b (k₀ + j) (-1)) := by rw [hsm.1]; exact hu_mem
          have hcm2 : D.b (k₀ + j) (-2) = (D.b (k₀ + j) (-1)) ^ 2 * D.b (k₀ + (j - 1)) (-1) := by
            rw [hsm.1]; exact hsm.2.2
          exact edgeKilled_contradiction (D.b_dual (k₀ + j)) (D.b_zero (k₀ + j)) (D.b_one (k₀ + j))
            (parseval_r2Lim D (k₀ + j)) hu_mem' hi_mem hcm2 hsj.2.1
            (hwL_inf (j - 1) (by omega)) (hwR_inf j (by omega)) hedge_ok
        · simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨_, hedges⟩
          obtain ⟨v, hv_lt, hv_al, hv_mem⟩ := hprev (j + 1) (by omega)
          have hedge_v := (allPow2_iff 8 0 _).mp hedges v (Nat.zero_le _) (by simpa using hv_lt)
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hedge_v
          have hedge_ok := hedge_v.resolve_left (not_not.mpr hv_al)
          rw [round_lr_ok r hv_lt hv_al, hlr_i] at hedge_ok
          have hsj := hstep j
          have hsp := hstep (j + 1)
          have hidx : k₀ + (j + 1) = k₀ + j + 1 := by omega
          rw [← hidx] at hsj
          have hi_mem' : (boxAt i).mem (D.b (k₀ + (j + 1)) (-1)) := by rw [hsj.1]; exact hi_mem
          have hcm2 : D.b (k₀ + (j + 1)) (-2) =
              (D.b (k₀ + (j + 1)) (-1)) ^ 2 * D.b (k₀ + j) (-1) := by
            rw [hsj.1]; exact hsj.2.2
          exact edgeKilled_contradiction (D.b_dual (k₀ + (j + 1))) (D.b_zero (k₀ + (j + 1)))
            (D.b_one (k₀ + (j + 1))) (parseval_r2Lim D (k₀ + (j + 1))) hi_mem' hv_mem hcm2
            hsp.2.1 (hwL_inf j (by omega)) (hwR_inf (j + 1) (by omega)) hedge_ok
  obtain ⟨i, hi_lt, hi_gt11, _⟩ := hind 11 le_rfl 22 (by omega)
  have hle11 := (allPow2_iff 8 0 _).mp check_killRound_le_11 i (Nat.zero_le _) (by simpa using hi_lt)
  rw [decide_eq_true_eq] at hle11
  omega

end Erdos513.BoxElimCert
