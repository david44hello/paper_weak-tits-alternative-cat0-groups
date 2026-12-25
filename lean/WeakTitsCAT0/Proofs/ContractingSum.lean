-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Defs
public import WeakTitsCAT0.Proofs.DriftConcentration
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contracting Averages for Non-Amenable Groups and Symmetric Kesten Decay

Adapts the contracting-average theorem for non-amenable discrete groups from
[`openai/math`](https://github.com/openai/math) (Apache-2.0 license, specifically the
contracting-sum core of
`OAI/Analysis/Unitarizability/{Model,Regular,Average,VectorMean,CompactMean,Contracting}.lean`)
to `IsAmenableGroup`, and derives Kesten's exponential point-mass decay for the symmetrized
product step law `s⁻¹ * t` on `S × S`.
-/

@[expose] public section

namespace WeakTitsCAT0

namespace Contracting

open Finset Filter Topology
open scoped BoundedContinuousFunction ComplexConjugate InnerProductSpace

noncomputable section

/-- The Hilbert space `ℓ²(G, ℂ)`. -/
abbrev ScalarL2 (G : Type*) := lp (fun _ : G => ℂ) 2

/-- Indicator function of a finite subset `U ⊆ G` in `ℓ²(G, ℂ)`. -/
def indicatorL2 {G : Type*} [DecidableEq G] (U : Finset G) : ScalarL2 G :=
  ∑ x ∈ U, lp.single 2 x 1

@[simp] theorem indicatorL2_apply {G : Type*} [DecidableEq G] (U : Finset G) (x : G) :
    indicatorL2 U x = if x ∈ U then 1 else 0 := by
  change (∑ i ∈ U, lp.single 2 i (1 : ℂ)) x = _
  rw [lp.coeFn_sum]
  simp [Finset.sum_apply, lp.coeFn_single, Pi.single_apply]

theorem indicatorL2_norm_sq {G : Type*} [DecidableEq G] (U : Finset G) :
    ‖indicatorL2 U‖ ^ 2 = U.card := by
  have h := lp.norm_sum_single (p := 2) (by norm_num) (fun _ : G => (1 : ℂ)) U
  simpa [indicatorL2] using h

theorem indicatorL2_norm {G : Type*} [DecidableEq G] (U : Finset G) :
    ‖indicatorL2 U‖ = Real.sqrt U.card := by
  rw [← indicatorL2_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem l2_norm_sq {G : Type*} (ξ : ScalarL2 G) : ‖ξ‖ ^ 2 = ∑' x, ‖ξ x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ξ

theorem summable_l2_sq {G : Type*} (ξ : ScalarL2 G) : Summable (fun x => ‖ξ x‖ ^ 2) := by
  simpa using (lp.memℓp ξ).summable (by norm_num)

def reindexL2 {G : Type*} (e : G ≃ G) (ξ : ScalarL2 G) : ScalarL2 G :=
  ⟨fun x => ξ (e x), memℓp_gen (((lp.memℓp ξ).summable (by norm_num)).comp_injective e.injective)⟩

@[simp] theorem reindexL2_apply {G : Type*} (e : G ≃ G) (ξ : ScalarL2 G) (x : G) :
    reindexL2 e ξ x = ξ (e x) := rfl

theorem reindexL2_norm {G : Type*} (e : G ≃ G) (ξ : ScalarL2 G) : ‖reindexL2 e ξ‖ = ‖ξ‖ := by
  have hs : ‖reindexL2 e ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [l2_norm_sq, l2_norm_sq]
    exact e.tsum_eq (fun x => ‖ξ x‖ ^ 2)
  nlinarith [norm_nonneg (reindexL2 e ξ), norm_nonneg ξ]

def reindexIsometry {G : Type*} (e : G ≃ G) : ScalarL2 G →ₗᵢ[ℂ] ScalarL2 G where
  toFun := reindexL2 e
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' := reindexL2_norm e

/-- The right regular representation `(rightRegular t ξ) x = ξ (x * t)`. -/
def rightRegular {G : Type*} [Group G] : G →* (ScalarL2 G →L[ℂ] ScalarL2 G) where
  toFun t := (reindexIsometry (Equiv.mulRight t)).toContinuousLinearMap
  map_one' := by ext ξ x; simp [reindexIsometry, reindexL2]
  map_mul' s t := by ext ξ x; simp [reindexIsometry, reindexL2, mul_assoc]

@[simp] theorem rightRegular_apply {G : Type*} [Group G] (t : G) (ξ : ScalarL2 G) (x : G) :
    rightRegular t ξ x = ξ (x * t) := rfl

theorem rightRegular_norm_map {G : Type*} [Group G] (t : G) (ξ : ScalarL2 G) :
    ‖rightRegular t ξ‖ = ‖ξ‖ :=
  reindexL2_norm (Equiv.mulRight t) ξ

theorem rightRegular_opNorm {G : Type*} [Group G] (g : G) : ‖rightRegular g‖ = 1 := by
  classical
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro ξ
    simp [rightRegular_norm_map]
  · have h := (rightRegular g).le_opNorm (indicatorL2 ({1} : Finset G))
    simpa [rightRegular_norm_map, indicatorL2_norm] using h

theorem regular_sum_norm_le {G : Type*} [Group G] (S : Finset G) :
    ‖∑ g ∈ S, rightRegular g‖ ≤ (S.card : ℝ) := by
  calc
    ‖∑ g ∈ S, rightRegular g‖ ≤ ∑ g ∈ S, ‖rightRegular g‖ := norm_sum_le _ _
    _ = (S.card : ℝ) := by simp [rightRegular_opNorm]

/-! ### Finite Hilbert-space variance identity -/

theorem sum_pairwise_sq {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset I) (v : I → H) :
    ∑ i ∈ S, ∑ j ∈ S, ‖v i - v j‖ ^ 2 =
      2 * (S.card : ℝ) * (∑ i ∈ S, ‖v i‖ ^ 2) - 2 * ‖∑ i ∈ S, v i‖ ^ 2 := by
  have hs : (∑ i ∈ S, ∑ j ∈ S, (inner ℂ (v i) (v j)).re) =
      ‖∑ i ∈ S, v i‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ]
    simp only [sum_inner, inner_sum, map_sum]
    exact Finset.sum_comm
  simp_rw [@norm_sub_sq ℂ H]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [← Finset.mul_sum]
  change _ - 2 * (∑ i ∈ S, ∑ j ∈ S, (inner ℂ (v i) (v j)).re) + _ = _
  rw [hs]
  ring

theorem pairwise_sq_le_sum {H I : Type*} [NormedAddCommGroup H]
    (S : Finset I) (v : I → H) {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    ‖v i - v j‖ ^ 2 ≤ ∑ a ∈ S, ∑ b ∈ S, ‖v a - v b‖ ^ 2 :=
  (Finset.single_le_sum (fun b _ => sq_nonneg ‖v i - v b‖) hj).trans
    (Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg (s := S) (fun b _ => sq_nonneg ‖v a - v b‖)) hi)

theorem regular_sum_variance {G : Type*} [Group G] (S : Finset G) (ξ : ScalarL2 G)
    (hξ : ‖ξ‖ = 1) :
    ∑ g ∈ S, ∑ h ∈ S, ‖rightRegular g ξ - rightRegular h ξ‖ ^ 2 =
      2 * ((S.card : ℝ) ^ 2 - ‖∑ g ∈ S, rightRegular g ξ‖ ^ 2) := by
  rw [sum_pairwise_sq]
  simp only [rightRegular_norm_map, hξ, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

theorem exists_unit_near_opNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) (hA : c < ‖A‖) :
    ∃ ξ : H, ‖ξ‖ = 1 ∧ c < ‖A ξ‖ := by
  by_contra h
  push Not at h
  exact (not_le_of_gt hA) (ContinuousLinearMap.opNorm_le_of_unit_norm hc h)

theorem almost_invariant_of_sum_norm {G : Type*} [Group G] (S : Finset G) (h1 : (1 : G) ∈ S)
    (hS : ‖∑ g ∈ S, rightRegular g‖ = (S.card : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ScalarL2 G, ‖ξ‖ = 1 ∧ ∀ g ∈ S, ‖rightRegular g ξ - ξ‖ < ε := by
  have hd : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  let c := Real.sqrt (max 0 ((S.card : ℝ) ^ 2 - ε ^ 2 / 2))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = max 0 ((S.card : ℝ) ^ 2 - ε ^ 2 / 2) :=
    Real.sq_sqrt (le_max_left _ _)
  have hcd : c < (S.card : ℝ) := by
    have hm : max 0 ((S.card : ℝ) ^ 2 - ε ^ 2 / 2) < (S.card : ℝ) ^ 2 :=
      max_lt (sq_pos_of_pos hd) (by nlinarith [sq_pos_of_pos hε])
    nlinarith
  obtain ⟨ξ, hξ, hclose⟩ := exists_unit_near_opNorm
    (∑ g ∈ S, rightRegular g) hc (by rwa [hS])
  have hclose' : c < ‖∑ g ∈ S, rightRegular g ξ‖ := by
    simpa only [FunLike.coe_sum, Finset.sum_apply] using hclose
  have hdefect : 2 * ((S.card : ℝ) ^ 2 - ‖∑ g ∈ S, rightRegular g ξ‖ ^ 2) < ε ^ 2 := by
    have hm := le_max_right 0 ((S.card : ℝ) ^ 2 - ε ^ 2 / 2)
    nlinarith [norm_nonneg (∑ g ∈ S, rightRegular g ξ)]
  refine ⟨ξ, hξ, fun g hg => ?_⟩
  have hp := pairwise_sq_le_sum S (fun g => rightRegular g ξ) hg h1
  rw [regular_sum_variance S ξ hξ] at hp
  have he : rightRegular (1 : G) ξ = ξ := by ext x; simp
  rw [he] at hp
  nlinarith [norm_nonneg (rightRegular g ξ - ξ)]

/-! ### Vector means and weak-* compactness for `IsAmenableGroup` -/

section VectorMeans

variable {G : Type*} [Group G]

def vectorMeanValue (ξ : ScalarL2 G) (b : @BoundedContinuousFunction G ℂ ⊥ _) : ℂ :=
  ∑' x, (‖ξ x‖ ^ 2 : ℝ) * b (x⁻¹)

theorem vectorMean_summable (ξ : ScalarL2 G) (b : @BoundedContinuousFunction G ℂ ⊥ _) :
    Summable (fun x => (‖ξ x‖ ^ 2 : ℝ) * b (x⁻¹) : G → ℂ) := by
  let _ : TopologicalSpace G := ⊥
  apply Summable.of_norm_bounded ((summable_l2_sq ξ).mul_right ‖b‖)
  intro x
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ξ x‖)]
  exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm _) (sq_nonneg _)

theorem vectorMean_norm_le (ξ : ScalarL2 G) (b : @BoundedContinuousFunction G ℂ ⊥ _) :
    letI : TopologicalSpace G := ⊥
    ‖vectorMeanValue ξ b‖ ≤ ‖ξ‖ ^ 2 * ‖b‖ := by
  let _ : TopologicalSpace G := ⊥
  have hb : ∀ x, ‖(‖ξ x‖ ^ 2 : ℝ) * b (x⁻¹)‖ ≤ ‖ξ x‖ ^ 2 * ‖b‖ := by
    intro x
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ξ x‖)]
    exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm _) (sq_nonneg _)
  calc
    ‖vectorMeanValue ξ b‖ ≤ ∑' x, ‖(‖ξ x‖ ^ 2 : ℝ) * b (x⁻¹)‖ :=
      norm_tsum_le_tsum_norm (vectorMean_summable ξ b).norm
    _ ≤ ∑' x, ‖ξ x‖ ^ 2 * ‖b‖ :=
      Summable.tsum_le_tsum hb (vectorMean_summable ξ b).norm ((summable_l2_sq ξ).mul_right ‖b‖)
    _ = ‖ξ‖ ^ 2 * ‖b‖ := by rw [tsum_mul_right, ← l2_norm_sq]

def vectorMeanLinear (ξ : ScalarL2 G) : (@BoundedContinuousFunction G ℂ ⊥ _) →ₗ[ℂ] ℂ where
  toFun := vectorMeanValue ξ
  map_add' b c := by
    let _ : TopologicalSpace G := ⊥
    simp only [vectorMeanValue, BoundedContinuousFunction.add_apply, mul_add]
    exact (vectorMean_summable ξ b).tsum_add (vectorMean_summable ξ c)
  map_smul' z b := by
    let _ : TopologicalSpace G := ⊥
    simp only [vectorMeanValue, BoundedContinuousFunction.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    simp_rw [← mul_assoc, mul_comm _ z, mul_assoc]
    exact tsum_mul_left

def vectorMean (ξ : ScalarL2 G) : (@BoundedContinuousFunction G ℂ ⊥ _) →L[ℂ] ℂ :=
  letI : TopologicalSpace G := ⊥
  (vectorMeanLinear ξ).mkContinuous (‖ξ‖ ^ 2) (vectorMean_norm_le ξ)

@[simp] theorem vectorMean_apply (ξ : ScalarL2 G) (b : @BoundedContinuousFunction G ℂ ⊥ _) :
    vectorMean ξ b = vectorMeanValue ξ b := rfl

theorem vectorMean_one (ξ : ScalarL2 G) :
    letI : TopologicalSpace G := ⊥
    vectorMean ξ (BoundedContinuousFunction.const G 1) = (‖ξ‖ ^ 2 : ℝ) := by
  let _ : TopologicalSpace G := ⊥
  simp only [vectorMean_apply, vectorMeanValue, BoundedContinuousFunction.const_apply, mul_one]
  rw [← Complex.ofReal_tsum, ← l2_norm_sq]

theorem vectorMean_opNorm_le (ξ : ScalarL2 G) :
    letI : TopologicalSpace G := ⊥
    ‖vectorMean ξ‖ ≤ ‖ξ‖ ^ 2 := by
  let _ : TopologicalSpace G := ⊥
  exact ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) (vectorMean_norm_le ξ)

theorem vectorMean_positive (ξ : ScalarL2 G) (b : @BoundedContinuousFunction G ℂ ⊥ _)
    (hb : ∀ x, 0 ≤ (b x).re ∧ (b x).im = 0) :
    0 ≤ (vectorMean ξ b).re ∧ (vectorMean ξ b).im = 0 := by
  change 0 ≤ (∑' x, (‖ξ x‖ ^ 2 : ℝ) * b (x⁻¹)).re ∧
    (∑' x, (‖ξ x‖ ^ 2 : ℝ) * b (x⁻¹)).im = 0
  rw [Complex.re_tsum (vectorMean_summable ξ b), Complex.im_tsum (vectorMean_summable ξ b)]
  constructor
  · apply tsum_nonneg
    intro x
    simpa only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using mul_nonneg (sq_nonneg ‖ξ x‖) (hb x⁻¹).1
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add,
      fun x => (hb x).2, mul_zero, tsum_zero]

theorem vectorMean_translate (ξ : ScalarL2 G) (g : G) (b : @BoundedContinuousFunction G ℂ ⊥ _) :
    vectorMean ξ (leftTranslateDisc g b) = vectorMean (rightRegular g⁻¹ ξ) b := by
  change (∑' x, (‖ξ x‖ ^ 2 : ℝ) * b (g⁻¹ * x⁻¹)) =
    ∑' x, (‖ξ (x * g⁻¹)‖ ^ 2 : ℝ) * b x⁻¹
  rw [← (Equiv.mulRight g).tsum_eq (fun x => (‖ξ (x * g⁻¹)‖ ^ 2 : ℝ) * b x⁻¹)]
  simp [mul_assoc]

theorem norm_sq_difference_le (a b : ℂ) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have he : |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
    conv_rhs => rw [← abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    rw [← abs_mul]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b)
    (add_nonneg (norm_nonneg a) (norm_nonneg b))

omit [Group G] in
theorem l2_square_difference_bound (ξ η : ScalarL2 G) :
    Summable (fun x => |‖ξ x‖ ^ 2 - ‖η x‖ ^ 2|) ∧
    (∑' x, |‖ξ x‖ ^ 2 - ‖η x‖ ^ 2|) ≤ ‖ξ - η‖ * (‖ξ‖ + ‖η‖) := by
  have hp : (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal := by
    norm_num [Real.HolderConjugate]
    constructor <;> norm_num
  have h1 := lp.tsum_mul_le_mul_norm hp (ξ - η) ξ
  have h2 := lp.tsum_mul_le_mul_norm hp (ξ - η) η
  have hsum := h1.1.add h2.1
  have hb : ∀ x, |‖ξ x‖ ^ 2 - ‖η x‖ ^ 2| ≤ ‖(ξ - η) x‖ * ‖ξ x‖ + ‖(ξ - η) x‖ * ‖η x‖ := by
    intro x
    simpa [mul_add] using norm_sq_difference_le (ξ x) (η x)
  have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hsum
  refine ⟨hs, ?_⟩
  calc
    (∑' x, |‖ξ x‖ ^ 2 - ‖η x‖ ^ 2|) ≤ ∑' x, (‖(ξ - η) x‖ * ‖ξ x‖ + ‖(ξ - η) x‖ * ‖η x‖) :=
      Summable.tsum_le_tsum hb hs hsum
    _ = (∑' x, ‖(ξ - η) x‖ * ‖ξ x‖) + ∑' x, ‖(ξ - η) x‖ * ‖η x‖ := h1.1.tsum_add h2.1
    _ ≤ ‖ξ - η‖ * ‖ξ‖ + ‖ξ - η‖ * ‖η‖ := add_le_add h1.2 h2.2
    _ = ‖ξ - η‖ * (‖ξ‖ + ‖η‖) := (mul_add _ _ _).symm

theorem vectorMean_difference_bound (ξ η : ScalarL2 G) (b : @BoundedContinuousFunction G ℂ ⊥ _) :
    letI : TopologicalSpace G := ⊥
    ‖vectorMean ξ b - vectorMean η b‖ ≤ ‖ξ - η‖ * (‖ξ‖ + ‖η‖) * ‖b‖ := by
  let _ : TopologicalSpace G := ⊥
  let f : G → ℂ := fun x => ((‖ξ x‖ ^ 2 - ‖η x‖ ^ 2 : ℝ) : ℂ) * b x⁻¹
  have hf : Summable f := ((vectorMean_summable ξ b).sub (vectorMean_summable η b)).congr
    (fun x => by dsimp [f]; push_cast; ring)
  have he : vectorMean ξ b - vectorMean η b = ∑' x, f x := by
    rw [vectorMean_apply, vectorMean_apply, vectorMeanValue, vectorMeanValue,
      ← (vectorMean_summable ξ b).tsum_sub (vectorMean_summable η b)]
    apply tsum_congr
    intro x
    dsimp [f]
    push_cast
    ring
  have hsq := l2_square_difference_bound ξ η
  have hb : ∀ x, ‖f x‖ ≤ |‖ξ x‖ ^ 2 - ‖η x‖ ^ 2| * ‖b‖ := by
    intro x
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm _) (abs_nonneg _)
  rw [he]
  calc
    ‖∑' x, f x‖ ≤ ∑' x, ‖f x‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' x, |‖ξ x‖ ^ 2 - ‖η x‖ ^ 2| * ‖b‖ :=
      Summable.tsum_le_tsum hb hf.norm (hsq.1.mul_right ‖b‖)
    _ = (∑' x, |‖ξ x‖ ^ 2 - ‖η x‖ ^ 2|) * ‖b‖ := tsum_mul_right
    _ ≤ ‖ξ - η‖ * (‖ξ‖ + ‖η‖) * ‖b‖ := mul_le_mul_of_nonneg_right hsq.2 (norm_nonneg _)

theorem vectorMean_translation_bound (ξ : ScalarL2 G) (hξ : ‖ξ‖ = 1)
    (g : G) (b : @BoundedContinuousFunction G ℂ ⊥ _) :
    letI : TopologicalSpace G := ⊥
    ‖vectorMean ξ (leftTranslateDisc g b) - vectorMean ξ b‖ ≤
      2 * ‖b‖ * ‖rightRegular g⁻¹ ξ - ξ‖ := by
  let _ : TopologicalSpace G := ⊥
  rw [vectorMean_translate]
  have h := vectorMean_difference_bound (rightRegular g⁻¹ ξ) ξ b
  rw [rightRegular_norm_map, hξ] at h
  nlinarith

theorem amenable_of_approximate_means
    (h : letI : TopologicalSpace G := ⊥
      ∀ (S : Finset G) (ε : ℝ), 0 < ε →
      ∃ m : (G →ᵇ ℂ) →L[ℂ] ℂ,
        ‖m‖ ≤ 1 ∧ m (BoundedContinuousFunction.const G (1 : ℂ)) = 1 ∧
        (∀ b : G →ᵇ ℂ, (∀ x, 0 ≤ (b x).re ∧ (b x).im = 0) →
          0 ≤ (m b).re ∧ (m b).im = 0) ∧
        ∀ g ∈ S, ∀ b : G →ᵇ ℂ, ‖m (leftTranslateDisc g b) - m b‖ ≤ ε * ‖b‖) :
    IsAmenableGroup G := by
  classical
  let _ : TopologicalSpace G := ⊥
  let J := Finset G × ℕ
  have hm : ∀ a : J, ∃ m : (G →ᵇ ℂ) →L[ℂ] ℂ,
      ‖m‖ ≤ 1 ∧ m (BoundedContinuousFunction.const G (1 : ℂ)) = 1 ∧
      (∀ b : G →ᵇ ℂ, (∀ x, 0 ≤ (b x).re ∧ (b x).im = 0) →
        0 ≤ (m b).re ∧ (m b).im = 0) ∧
      ∀ g ∈ a.1, ∀ b : G →ᵇ ℂ, ‖m (leftTranslateDisc g b) - m b‖ ≤
        (1 / ((a.2 : ℝ) + 1)) * ‖b‖ := by
    intro a
    exact h a.1 _ (by positivity)
  choose m hm using hm
  let μ : J → WeakDual ℂ (G →ᵇ ℂ) := fun a => StrongDual.toWeakDual (m a)
  have hball : ∀ a, μ a ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (G →ᵇ ℂ)) 1 := by
    intro a
    change m a ∈ Metric.closedBall 0 1
    simpa [Metric.mem_closedBall, dist_zero_right] using (hm a).1
  obtain ⟨M, _, hM⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ (G →ᵇ ℂ)) 1).exists_mapClusterPt
      (f := (atTop : Filter J)) (u := μ)
      (by
        rw [Filter.le_principal_iff]
        change ∀ᶠ a in (atTop : Filter J),
          μ a ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (G →ᵇ ℂ)) 1
        exact Filter.Eventually.of_forall hball)
  refine ⟨M.toStrongDual.toLinearMap, ?_, ?_, ?_⟩
  · have hc : IsClosed {M : WeakDual ℂ (G →ᵇ ℂ) | M (BoundedContinuousFunction.const G (1 : ℂ)) = 1} :=
      isClosed_eq (WeakDual.eval_continuous _) continuous_const
    exact hc.mem_of_mapClusterPt hM (Filter.Eventually.of_forall (fun a => (hm a).2.1))
  · intro b hb
    have hr : IsClosed {M : WeakDual ℂ (G →ᵇ ℂ) | 0 ≤ (M b).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp (WeakDual.eval_continuous b))
    have hi : IsClosed {M : WeakDual ℂ (G →ᵇ ℂ) | (M b).im = 0} :=
      isClosed_eq (Complex.continuous_im.comp (WeakDual.eval_continuous b)) continuous_const
    exact (hr.inter hi).mem_of_mapClusterPt hM
      (Filter.Eventually.of_forall (fun a => (hm a).2.2.1 b hb))
  · intro g b
    have hsmall : ∀ ε : ℝ, 0 < ε → ‖M (leftTranslateDisc g b) - M b‖ ≤ ε := by
      intro ε hε
      have hc : IsClosed {M : WeakDual ℂ (G →ᵇ ℂ) | ‖M (leftTranslateDisc g b) - M b‖ ≤ ε} :=
        isClosed_le (((WeakDual.eval_continuous (leftTranslateDisc g b)).sub
          (WeakDual.eval_continuous b)).norm) continuous_const
      apply hc.mem_of_mapClusterPt hM
      obtain ⟨n, hn⟩ := exists_nat_gt (‖b‖ / ε)
      apply Filter.eventually_atTop.mpr
      refine ⟨({g}, n), fun a ha => ?_⟩
      have hg : g ∈ a.1 := ha.1 (Finset.mem_singleton_self g)
      have hna : (n : ℝ) ≤ a.2 := by exact_mod_cast ha.2
      have hpos : (0 : ℝ) < a.2 + 1 := by positivity
      have hbn : ‖b‖ < ε * (n : ℝ) := by
        have := (div_lt_iff₀ hε).mp hn
        nlinarith
      have he : (1 / ((a.2 : ℝ) + 1)) * ‖b‖ ≤ ε := by
        rw [one_div_mul_eq_div]
        apply (div_le_iff₀ hpos).mpr
        nlinarith
      exact ((hm a).2.2.2 g hg b).trans he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    by_contra hne
    have hp : 0 < ‖M (leftTranslateDisc g b) - M b‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have := hsmall (‖M (leftTranslateDisc g b) - M b‖ / 2) (by positivity)
    linarith

theorem amenable_of_all_sum_norm
    (h : ∀ S : Finset G, 1 ∈ S → ‖∑ g ∈ S, rightRegular g‖ = (S.card : ℝ)) :
    IsAmenableGroup G := by
  classical
  let _ : TopologicalSpace G := ⊥
  apply amenable_of_approximate_means
  intro S ε hε
  let T := insert 1 (S.image fun g => g⁻¹)
  have h1 : (1 : G) ∈ T := mem_insert_self _ _
  obtain ⟨ξ, hξ, hinv⟩ := almost_invariant_of_sum_norm T h1 (h T h1)
    (show 0 < ε / 2 by positivity)
  refine ⟨vectorMean ξ, ?_, ?_, vectorMean_positive ξ, ?_⟩
  · simpa [hξ] using vectorMean_opNorm_le ξ
  · rw [vectorMean_one, hξ]
    norm_num
  · intro g hg b
    have hg' : g⁻¹ ∈ T := mem_insert_of_mem (mem_image.mpr ⟨g, hg, rfl⟩)
    have hb := vectorMean_translation_bound ξ hξ g b
    have hi := hinv g⁻¹ hg'
    calc
      ‖vectorMean ξ (leftTranslateDisc g b) - vectorMean ξ b‖ ≤
          2 * ‖b‖ * ‖rightRegular g⁻¹ ξ - ξ‖ := hb
      _ ≤ 2 * ‖b‖ * (ε / 2) := mul_le_mul_of_nonneg_left hi.le (by positivity)
      _ = ε * ‖b‖ := by ring

/-- Non-amenability provides a finite set `S` with `1 ∈ S`, `2 ≤ S.card`, and strict
contraction `‖∑ g ∈ S, rightRegular g‖ ≤ S.card * ρ` for some `0 < ρ < 1`. -/
theorem exists_contracting_sum (hG : ¬ IsAmenableGroup G) :
    ∃ S : Finset G, 1 ∈ S ∧ 2 ≤ S.card ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ‖∑ g ∈ S, rightRegular g‖ ≤ (S.card : ℝ) * ρ := by
  classical
  have hex : ∃ S : Finset G, 1 ∈ S ∧ ‖∑ g ∈ S, rightRegular g‖ < (S.card : ℝ) := by
    by_contra hnot
    push Not at hnot
    exact hG (amenable_of_all_sum_norm
      (fun S h1 => le_antisymm (regular_sum_norm_le S) (hnot S h1)))
  obtain ⟨S, h1, hlt⟩ := hex
  have hd : 0 < S.card := card_pos.mpr ⟨1, h1⟩
  have hd2 : 2 ≤ S.card := by
    by_contra hnot
    have hc : S.card = 1 := by omega
    obtain ⟨g, rfl⟩ := card_eq_one.mp hc
    have hg : g = 1 := by simpa [eq_comm] using h1
    subst g
    simp only [sum_singleton, rightRegular_opNorm, card_singleton, Nat.cast_one,
      lt_self_iff_false] at hlt
  have hdR : (0 : ℝ) < S.card := by exact_mod_cast hd
  obtain ⟨t, hAt, htd⟩ := exists_between hlt
  have ht : 0 < t := lt_of_le_of_lt (norm_nonneg _) hAt
  refine ⟨S, h1, hd2, t / S.card, div_pos ht hdR, (div_lt_one hdR).mpr htd, ?_⟩
  rw [mul_div_cancel₀ _ hdR.ne']
  exact hAt.le

/-! ### Symmetric Kesten Decay from `exists_contracting_sum` -/

/-- `rightRegular g⁻¹` is the Hilbert-space adjoint of `rightRegular g`. -/
theorem inner_rightRegular (g : G) (ξ η : ScalarL2 G) :
    ⟪rightRegular g⁻¹ ξ, η⟫_ℂ = ⟪ξ, rightRegular g η⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← (Equiv.mulRight g).tsum_eq]
  apply tsum_congr
  intro x
  simp [rightRegular_apply, mul_assoc]

/-- The inverse-averaged operator `∑ g ∈ S, rightRegular g⁻¹` has the same operator norm bound
as `∑ g ∈ S, rightRegular g`. -/
theorem norm_sum_rightRegular_inv_le (S : Finset G) {c : ℝ} (hc : 0 ≤ c)
    (hS : ‖∑ g ∈ S, rightRegular g‖ ≤ c) :
    ‖∑ g ∈ S, rightRegular g⁻¹‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro ξ
  have hinner : ⟪(∑ g ∈ S, rightRegular g⁻¹) ξ, (∑ g ∈ S, rightRegular g⁻¹) ξ⟫_ℂ =
      ⟪ξ, (∑ g ∈ S, rightRegular g) ((∑ g ∈ S, rightRegular g⁻¹) ξ)⟫_ℂ := by
    rw [FunLike.coe_sum, Finset.sum_apply, sum_inner]
    rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]
    apply Finset.sum_congr rfl; intro g _
    exact inner_rightRegular g ξ _
  have hsq : ‖(∑ g ∈ S, rightRegular g⁻¹) ξ‖ ^ 2 ≤
      ‖ξ‖ * (c * ‖(∑ g ∈ S, rightRegular g⁻¹) ξ‖) := by
    have h1 : ‖(∑ g ∈ S, rightRegular g⁻¹) ξ‖ ^ 2 =
        ‖⟪(∑ g ∈ S, rightRegular g⁻¹) ξ, (∑ g ∈ S, rightRegular g⁻¹) ξ⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [h1, hinner]
    calc ‖⟪ξ, (∑ g ∈ S, rightRegular g) ((∑ g ∈ S, rightRegular g⁻¹) ξ)⟫_ℂ‖
        ≤ ‖ξ‖ * ‖(∑ g ∈ S, rightRegular g) ((∑ g ∈ S, rightRegular g⁻¹) ξ)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖∑ g ∈ S, rightRegular g‖ * ‖(∑ g ∈ S, rightRegular g⁻¹) ξ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖ξ‖ * (c * ‖(∑ g ∈ S, rightRegular g⁻¹) ξ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS (norm_nonneg _)) (norm_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg ((∑ g ∈ S, rightRegular g⁻¹) ξ)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hc (norm_nonneg _)
  · nlinarith

/-- For any non-amenable discrete group `G`, there exists a finitely supported symmetric
probability distribution `μ` and `r ∈ (0, 1)` such that the `n`-step random walk satisfies
`P(w_n = h) ≤ r ^ n` for every `n : ℕ` and every `h : G`. -/
theorem exists_symmetric_walk_kesten (hG : ¬ IsAmenableGroup G) :
    ∃ (μ : FinSuppProb G) (r : ℝ),
      μ.IsSymmetric ∧ 0 < r ∧ r < 1 ∧
      ∀ (n : ℕ) (h : G),
        pathProbOn μ μ.supp n (fun v => walkProd (fun i => (v i).1) = h) ≤ r ^ n := by
  classical
  obtain ⟨S, h1, hS2, ρ, hρ0, hρ1, hsum⟩ := exists_contracting_sum hG
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  -- Symmetrized step law: uniform distribution of s⁻¹ * t for (s, t) ∈ S ×ˢ S
  let supp : Finset G := (S ×ˢ S).image (fun p => p.1⁻¹ * p.2)
  let wt : G → ℝ := fun g =>
    (((S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = g)).card : ℝ) / (S.card : ℝ) ^ 2
  have hwt_nn : ∀ g, 0 ≤ wt g := fun g => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hwt_supp : ∀ g, g ∉ supp → wt g = 0 := by
    intro g hg
    dsimp only [wt]
    have hemp : (S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      apply hg
      exact Finset.mem_image.mpr ⟨p, hp, heq⟩
    simp [hemp]
  have hwt_sum : ∑ g ∈ supp, wt g = 1 := by
    dsimp only [wt]
    rw [← Finset.sum_div]
    have hfib_nat : ∑ g ∈ supp, ((S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = g)).card = (S ×ˢ S).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter (S ×ˢ S) supp (fun p => p.1⁻¹ * p.2)]
      rw [Finset.filter_true_of_mem]
      intro p hp
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hfib : (∑ g ∈ supp, (((S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = g)).card : ℝ)) =
        ((S ×ˢ S).card : ℝ) := by exact_mod_cast hfib_nat
    rw [hfib, Finset.card_product]
    push_cast
    field_simp [hSpos.ne']
  let μ : FinSuppProb G := ⟨supp, wt, hwt_nn, hwt_supp, hwt_sum⟩
  have hsym : μ.IsSymmetric := by
    intro g
    dsimp only [μ, wt]
    congr 1
    exact_mod_cast Finset.card_bij (fun (p : G × G) _ => (p.2, p.1))
      (fun p hp => by
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
        have h' := congrArg (·⁻¹) hp.2
        simpa [mul_inv_rev] using h')
      (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => by
        rw [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
        simp [← hp.2, mul_inv_rev])
  -- Define Markov operator P = ∑ g ∈ supp, (wt g : ℂ) • rightRegular g
  let A : ScalarL2 G →L[ℂ] ScalarL2 G := ((S.card : ℂ)⁻¹) • ∑ g ∈ S, rightRegular g
  let B : ScalarL2 G →L[ℂ] ScalarL2 G := ((S.card : ℂ)⁻¹) • ∑ g ∈ S, rightRegular g⁻¹
  let P : ScalarL2 G →L[ℂ] ScalarL2 G := ∑ g ∈ supp, ((wt g : ℝ) : ℂ) • rightRegular g
  have hP_eq : P = B * A := by
    dsimp only [P, A, B]
    rw [ContinuousLinearMap.mul_def]
    have hBA : ((S.card : ℂ)⁻¹ • ∑ g ∈ S, rightRegular g⁻¹).comp
        ((S.card : ℂ)⁻¹ • ∑ g ∈ S, rightRegular g) =
        (((S.card : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ •
          ∑ p ∈ S ×ˢ S, rightRegular (p.1⁻¹ * p.2) := by
      ext ξ x
      simp only [ContinuousLinearMap.comp_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, smul_eq_mul, rightRegular_apply, map_sum,
        map_smul]
      rw [Finset.sum_product, Finset.sum_comm]
      simp only [Finset.mul_sum, mul_assoc]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _
      push_cast
      ring
    rw [hBA]
    -- Group sum over S ×ˢ S by fibers of p ↦ p.1⁻¹ * p.2
    have hgroup : (∑ p ∈ S ×ˢ S, rightRegular (p.1⁻¹ * p.2)) =
        ∑ g ∈ supp, (((S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = g)).card : ℂ) • rightRegular g := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := supp) (g := fun p => p.1⁻¹ * p.2)
        (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
      apply Finset.sum_congr rfl; intro g _
      have hconst : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = g), rightRegular (p.1⁻¹ * p.2) =
          ∑ _p ∈ (S ×ˢ S).filter (fun p => p.1⁻¹ * p.2 = g), rightRegular g :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      ext ξ x
      simp
    rw [hgroup, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro g _
    rw [smul_smul]
    congr 1
    dsimp only [wt]
    push_cast
    ring
  -- Bound ‖P‖ ≤ ρ ^ 2
  have hA_norm : ‖A‖ ≤ ρ := by
    dsimp only [A]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc (S.card : ℝ)⁻¹ * ‖∑ g ∈ S, rightRegular g‖
        ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * ρ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hSpos.le)
      _ = ρ := by field_simp [hSpos.ne']
  have hB_norm : ‖B‖ ≤ ρ := by
    dsimp only [B]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hinv_sum := norm_sum_rightRegular_inv_le S (mul_nonneg hSpos.le hρ0.le) hsum
    calc (S.card : ℝ)⁻¹ * ‖∑ g ∈ S, rightRegular g⁻¹‖
        ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * ρ) :=
          mul_le_mul_of_nonneg_left hinv_sum (inv_nonneg.mpr hSpos.le)
      _ = ρ := by field_simp [hSpos.ne']
  have hP_norm : ‖P‖ ≤ ρ ^ 2 := by
    rw [hP_eq, sq]
    exact (ContinuousLinearMap.opNorm_comp_le B A).trans
      (mul_le_mul hB_norm hA_norm (norm_nonneg A) hρ0.le)
  -- Express P ^ n as the sum over n-step paths
  have hP_pow : ∀ n : ℕ,
      P ^ n = ∑ v : Fin n → supp, ((pathWeightOn μ supp v : ℝ) : ℂ) •
        rightRegular (walkProd (fun i => (v i).1)) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      have huniv : (Finset.univ : Finset (Fin 0 → supp)) = {Fin.elim0} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim v Fin.elim0
      rw [huniv, Finset.sum_singleton]
      simp [pathWeightOn, walkProd]
    | succ n ih =>
      rw [pow_succ', ih]
      -- Split Fin (n+1) → supp into supp × (Fin n → supp) via Fin.consEquiv
      have hsplit :
          (∑ v : Fin (n + 1) → supp, ((pathWeightOn μ supp v : ℝ) : ℂ) •
            rightRegular (walkProd (fun i => (v i).1))) =
          ∑ g : supp, ∑ v : Fin n → supp,
            (((wt g.1 : ℝ) : ℂ) • rightRegular g.1) *
            (((pathWeightOn μ supp v : ℝ) : ℂ) • rightRegular (walkProd (fun i => (v i).1))) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => supp))]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro g _
        apply Finset.sum_congr rfl; intro v _
        have hwt_cons : pathWeightOn μ supp (Fin.cons (α := fun _ => supp) g v) =
            wt g.1 * pathWeightOn μ supp v := by
          unfold pathWeightOn
          rw [Fin.prod_univ_succ]
          rfl
        have hprod_cons : walkProd (fun i => (Fin.cons (α := fun _ => supp) g v i).1) =
            g.1 * walkProd (fun i => (v i).1) := by
          unfold walkProd
          rw [List.ofFn_succ, List.prod_cons]
          rfl
        change ((pathWeightOn μ supp (Fin.cons (α := fun _ => supp) g v) : ℝ) : ℂ) •
            rightRegular (walkProd (fun i => (Fin.cons (α := fun _ => supp) g v i).1)) = _
        rw [hwt_cons, hprod_cons, map_mul, Complex.ofReal_mul]
        ext ξ x
        simp only [mul_apply_eq_comp, smul_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, map_smul, rightRegular_apply]
        ring
      rw [hsplit]
      rw [← Finset.sum_mul_sum]
      congr 1
      dsimp only [P]
      rw [Finset.univ_eq_attach, Finset.sum_attach supp (fun g => ((wt g : ℝ) : ℂ) • rightRegular g)]
  have hpow_le : ∀ m : ℕ, ‖P ^ m‖ ≤ (ρ ^ 2) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le (P ^ k) P).trans
        (mul_le_mul ih hP_norm (norm_nonneg P) (pow_nonneg (sq_nonneg ρ) k))
  refine ⟨μ, ρ ^ 2, hsym, sq_pos_of_pos hρ0, by nlinarith, fun n h => ?_⟩
  -- Evaluate (P ^ n) (indicatorL2 {h}) at 1 ∈ G
  have heval : ((P ^ n) (indicatorL2 ({h} : Finset G)) 1) =
      ((pathProbOn μ supp n (fun v => walkProd (fun i => (v i).1) = h) : ℝ) : ℂ) := by
    rw [hP_pow n]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      lp.coeFn_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rightRegular_apply, one_mul,
      indicatorL2_apply, Finset.mem_singleton]
    unfold pathProbOn
    push_cast
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp
  have hprob_nn : 0 ≤ pathProbOn μ supp n (fun v => walkProd (fun i => (v i).1) = h) :=
    Finset.sum_nonneg fun v _ => by split_ifs <;> [exact pathWeightOn_nonneg μ supp v; exact le_refl 0]
  have hcoord : ‖(P ^ n) (indicatorL2 ({h} : Finset G)) 1‖ ≤
      ‖(P ^ n) (indicatorL2 ({h} : Finset G))‖ :=
    lp.norm_apply_le_norm (by norm_num) _ 1
  have h1 : pathProbOn μ supp n (fun v => walkProd (fun i => (v i).1) = h) =
      ‖(P ^ n) (indicatorL2 ({h} : Finset G)) 1‖ := by
    rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hprob_nn]
  have hind_norm : ‖indicatorL2 ({h} : Finset G)‖ = 1 := by
    rw [indicatorL2_norm, Finset.card_singleton]
    simp
  calc pathProbOn μ supp n (fun v => walkProd (fun i => (v i).1) = h)
      = ‖(P ^ n) (indicatorL2 ({h} : Finset G)) 1‖ := h1
    _ ≤ ‖(P ^ n) (indicatorL2 ({h} : Finset G))‖ := hcoord
    _ ≤ ‖P ^ n‖ * ‖indicatorL2 ({h} : Finset G)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖P ^ n‖ := by rw [hind_norm, mul_one]
    _ ≤ (ρ ^ 2) ^ n := hpow_le n

end VectorMeans

end

end Contracting

end WeakTitsCAT0
