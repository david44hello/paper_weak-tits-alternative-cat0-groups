-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Defs

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint-Consistency Witnesses for the CAT(0), Random-Walk, and Spherical-Building Definitions

1. **Group-law witness (`Multiplicative ℤ` on `ℝ`):** satisfies `IsCAT0`, `ProperSpace`,
   `IsGeometricAction`, `AdamsBallmannCaprace`, `IsVirtuallyAbelian`, `SatisfiesNontrivialLaw`,
   `HasFullLimitSet`, and a nontrivial symmetric `FinSuppProb`.
2. **Spherical-building witness (3-ray tripod `Tripod3`):** satisfies `IsCAT0`, `ProperSpace`,
   `IsThickSphericalBuilding (GeodesicRay Tripod3.origin) titsAngle` (including the ambient
   triangle inequality on `titsAngle`), and `SphericalBuildingWeylTheory (GeodesicRay Tripod3.origin) titsAngle`.
-/

@[expose] public section

namespace WeakTitsCAT0

/-- Additive translation action of `Multiplicative ℤ` on `ℝ`. -/
noncomputable instance instMulActionMultIntReal : MulAction (Multiplicative ℤ) ℝ where
  smul n x := x + ((Multiplicative.toAdd n : ℤ) : ℝ)
  one_smul x := by
    change x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = x
    simp
  mul_smul m n x := by
    change x + ((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : ℝ) =
      (x + ((Multiplicative.toAdd n : ℤ) : ℝ)) + ((Multiplicative.toAdd m : ℤ) : ℝ)
    push_cast
    ring

/-- `ℝ` is a CAT(0) space. -/
theorem isCAT0_real : IsCAT0 ℝ := by
  refine ⟨fun x y => ⟨fun t => (1 - t) * x + t * y, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · intro s _ t _
    rw [Real.dist_eq, Real.dist_eq]
    have h : (1 - s) * x + s * y - ((1 - t) * x + t * y) = (s - t) * (y - x) := by ring
    rw [h, abs_mul, abs_sub_comm x y]
  · intro x y z γ η hγ hη t ht u hu
    have hγ0 : dist (γ t) x = t * dist x y := by
      have := hγ.2.2 t ht 0 ⟨le_refl 0, zero_le_one⟩
      rw [hγ.1, sub_zero, abs_of_nonneg ht.1] at this
      exact this
    have hγ1 : dist (γ t) y = (1 - t) * dist x y := by
      have := hγ.2.2 t ht 1 ⟨zero_le_one, le_refl 1⟩
      rw [hγ.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
      exact this
    have hη0 : dist (η u) x = u * dist x z := by
      have := hη.2.2 u hu 0 ⟨le_refl 0, zero_le_one⟩
      rw [hη.1, sub_zero, abs_of_nonneg hu.1] at this
      exact this
    have hη1 : dist (η u) z = (1 - u) * dist x z := by
      have := hη.2.2 u hu 1 ⟨zero_le_one, le_refl 1⟩
      rw [hη.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)] at this
      exact this
    have hγeq : γ t = (1 - t) * x + t * y := by
      rw [Real.dist_eq, Real.dist_eq] at hγ0 hγ1
      rcases le_total x y with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hγ0 hγ1
        have h1 : |γ t - x| = t * (y - x) := by linarith
        have h2 : |γ t - y| = (1 - t) * (y - x) := by linarith
        rcases le_total x (γ t) with h3 | h3
        · rw [abs_of_nonneg (sub_nonneg.mpr h3)] at h1; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h3)] at h1
          have h4 : γ t ≤ y := h3.trans hle
          rw [abs_of_nonpos (sub_nonpos.mpr h4)] at h2
          linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hγ0 hγ1
        rcases le_total (γ t) x with h3 | h3
        · rw [abs_of_nonpos (sub_nonpos.mpr h3)] at hγ0; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h3)] at hγ0
          have h4 : y ≤ γ t := hle.trans h3
          rw [abs_of_nonneg (sub_nonneg.mpr h4)] at hγ1
          linarith
    have hηeq : η u = (1 - u) * x + u * z := by
      rw [Real.dist_eq, Real.dist_eq] at hη0 hη1
      rcases le_total x z with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hη0 hη1
        rcases le_total x (η u) with h3 | h3
        · rw [abs_of_nonneg (sub_nonneg.mpr h3)] at hη0; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h3)] at hη0
          have h4 : η u ≤ z := h3.trans hle
          rw [abs_of_nonpos (sub_nonpos.mpr h4)] at hη1
          linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hη0 hη1
        rcases le_total (η u) x with h3 | h3
        · rw [abs_of_nonpos (sub_nonpos.mpr h3)] at hη0; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h3)] at hη0
          have h4 : z ≤ η u := hle.trans h3
          rw [abs_of_nonneg (sub_nonneg.mpr h4)] at hη1
          linarith
    rw [hγeq, hηeq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sq_abs]
    nlinarith

/-- `Multiplicative ℤ` acts geometrically on `ℝ`. -/
theorem isGeometricAction_multInt_real : IsGeometricAction (Multiplicative ℤ) ℝ := by
  refine ⟨isCAT0_real, ?_, ?_, ?_⟩
  · intro g
    refine Isometry.of_dist_eq fun x y => ?_
    change dist (x + ((Multiplicative.toAdd g : ℤ) : ℝ))
      (y + ((Multiplicative.toAdd g : ℤ) : ℝ)) = dist x y
    rw [Real.dist_eq, Real.dist_eq]
    ring_nf
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    have hsub : {g : Multiplicative ℤ | ((fun x : ℝ => g • x) '' K ∩ K).Nonempty} ⊆
        (Finset.Icc (-⌈2 * R⌉) ⌈2 * R⌉).image Multiplicative.ofAdd := by
      intro g hg
      rcases hg with ⟨y, ⟨x, hx, rfl⟩, hy⟩
      have hx' : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
      have hy' : |x + ((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ R := by
        have hdist : dist (g • x) (0 : ℝ) ≤ R := Metric.mem_closedBall.mp (hR hy)
        change dist (x + ((Multiplicative.toAdd g : ℤ) : ℝ)) (0 : ℝ) ≤ R at hdist
        rwa [Real.dist_eq, sub_zero] at hdist
      have hgabs : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ 2 * R := by
        have h1 : ((Multiplicative.toAdd g : ℤ) : ℝ) =
            (x + ((Multiplicative.toAdd g : ℤ) : ℝ)) - x := by ring
        rw [h1]
        linarith [abs_sub (x + ((Multiplicative.toAdd g : ℤ) : ℝ)) x]
      have hceil : (2 * R : ℝ) ≤ (⌈2 * R⌉ : ℤ) := Int.le_ceil _
      have hle1 : Multiplicative.toAdd g ≤ ⌈2 * R⌉ := by
        have : ((Multiplicative.toAdd g : ℤ) : ℝ) ≤ (⌈2 * R⌉ : ℤ) :=
          (le_abs_self _).trans (hgabs.trans hceil)
        exact_mod_cast this
      have hle2 : -⌈2 * R⌉ ≤ Multiplicative.toAdd g := by
        have : -((⌈2 * R⌉ : ℤ) : ℝ) ≤ ((Multiplicative.toAdd g : ℤ) : ℝ) := by
          linarith [neg_abs_le ((Multiplicative.toAdd g : ℤ) : ℝ)]
        exact_mod_cast this
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Multiplicative.toAdd g, ⟨hle2, hle1⟩, rfl⟩
    exact (Finset.finite_toSet _).subset hsub
  · refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, fun x => ?_⟩
    refine ⟨Multiplicative.ofAdd ⌊x⌋, x - (⌊x⌋ : ℝ), ⟨sub_nonneg.mpr (Int.floor_le x), ?_⟩, ?_⟩
    · linarith [Int.lt_floor_add_one x]
    · change (x - (⌊x⌋ : ℝ)) + ((Multiplicative.toAdd (Multiplicative.ofAdd ⌊x⌋) : ℤ) : ℝ) = x
      simp

/-- Every subgroup of `Multiplicative ℤ` is virtually abelian (in fact abelian),
so `AdamsBallmannCaprace` holds unconditionally for `Multiplicative ℤ` acting on `ℝ`. -/
theorem adamsBallmannCaprace_multInt_real :
    AdamsBallmannCaprace (Multiplicative ℤ) ℝ isGeometricAction_multInt_real := by
  intro H _
  refine ⟨⊤, ?_, inferInstance⟩
  intro x y
  ext
  exact mul_comm (x.1 : Multiplicative ℤ) (y.1 : Multiplicative ℤ)

/-- `Multiplicative ℤ` satisfies the commutator group law `[x, y] = 1`. -/
theorem satisfiesNontrivialLaw_multInt :
    SatisfiesNontrivialLaw (⊤ : Subgroup (Multiplicative ℤ)) := by
  refine ⟨2, FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹, ?_, ?_⟩
  · intro h
    have hred : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 *
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹).toWord =
        [(0, true), (1, true), (0, false), (1, false)] := by decide
    have h1 : (1 : FreeGroup (Fin 2)).toWord = [] := by decide
    rw [h, h1] at hred
    exact List.cons_ne_nil _ _ hred.symm
  · intro φ
    simp only [map_mul, map_inv]
    ext
    change (φ (FreeGroup.of 0)).1 * (φ (FreeGroup.of 1)).1 * ((φ (FreeGroup.of 0)).1)⁻¹ *
        ((φ (FreeGroup.of 1)).1)⁻¹ = 1
    rw [mul_comm (φ (FreeGroup.of 0)).1 (φ (FreeGroup.of 1)).1]
    group

/-- Symmetric simple random walk step distribution on `Multiplicative ℤ`. -/
noncomputable def simpleWalkMultInt : FinSuppProb (Multiplicative ℤ) where
  supp := {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)}
  weight g := if g = Multiplicative.ofAdd (1 : ℤ) ∨ g = Multiplicative.ofAdd (-1 : ℤ) then 1 / 2 else 0
  nonneg g := by split_ifs <;> norm_num
  support_subset g hg := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    exact ite_eq_right_iff.mpr fun h => absurd h (not_or.mpr hg)
  sum_eq_one := by
    have hne : Multiplicative.ofAdd (1 : ℤ) ≠ Multiplicative.ofAdd (-1 : ℤ) := by decide
    rw [Finset.sum_pair hne]
    norm_num

theorem simpleWalkMultInt_isSymmetric : simpleWalkMultInt.IsSymmetric := by
  intro g
  change (if g⁻¹ = Multiplicative.ofAdd (1 : ℤ) ∨ g⁻¹ = Multiplicative.ofAdd (-1 : ℤ)
      then (1 / 2 : ℝ) else 0) =
    if g = Multiplicative.ofAdd (1 : ℤ) ∨ g = Multiplicative.ofAdd (-1 : ℤ)
      then (1 / 2 : ℝ) else 0
  have hiff : (g⁻¹ = Multiplicative.ofAdd (1 : ℤ) ∨ g⁻¹ = Multiplicative.ofAdd (-1 : ℤ)) ↔
      (g = Multiplicative.ofAdd (1 : ℤ) ∨ g = Multiplicative.ofAdd (-1 : ℤ)) := by
    constructor <;> rintro (h | h)
    · right; rw [← inv_inv g, h]; rfl
    · left; rw [← inv_inv g, h]; rfl
    · right; rw [h]; rfl
    · left; rw [h]; rfl
  exact if_congr hiff rfl rfl

/-- `Multiplicative ℤ` acting on `ℝ` has full visual limit set `∂ℝ = {±∞}`. -/
theorem hasFullLimitSet_multInt_real : HasFullLimitSet (Multiplicative ℤ) (0 : ℝ) := by
  intro ξ
  have h1 : |ξ 1| = 1 := by
    have := ξ.dist_eq 1 0
    rw [ξ.map_zero', Real.dist_eq, sub_zero, NNReal.coe_one, NNReal.coe_zero, sub_zero, abs_one] at this
    exact this
  have hxi_formula : (∀ t : NNReal, ξ t = (t : ℝ)) ∨ (∀ t : NNReal, ξ t = -(t : ℝ)) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with hpos | hneg
    · left; intro t
      have ht0 := ξ.dist_eq t 0
      have ht1 := ξ.dist_eq t 1
      rw [ξ.map_zero', Real.dist_eq, sub_zero, NNReal.coe_zero, sub_zero,
        abs_of_nonneg t.coe_nonneg] at ht0
      rw [hpos, Real.dist_eq, NNReal.coe_one] at ht1
      rcases abs_eq t.coe_nonneg |>.mp ht0 with h | h
      · exact h
      · rw [h] at ht1
        have : |-((t : ℝ)) - 1| = (t : ℝ) + 1 := by
          rw [show -((t : ℝ)) - 1 = -((t : ℝ) + 1) by ring, abs_neg,
            abs_of_nonneg (by linarith [t.coe_nonneg])]
        rw [this] at ht1
        have : (t : ℝ) = 0 := by
          rcases le_total (t : ℝ) 1 with hle | hle
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at ht1; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ht1; linarith
        linarith
    · right; intro t
      have ht0 := ξ.dist_eq t 0
      have ht1 := ξ.dist_eq t 1
      rw [ξ.map_zero', Real.dist_eq, sub_zero, NNReal.coe_zero, sub_zero,
        abs_of_nonneg t.coe_nonneg] at ht0
      rw [hneg, Real.dist_eq, NNReal.coe_one] at ht1
      rcases abs_eq t.coe_nonneg |>.mp ht0 with h | h
      · rw [h] at ht1
        have : |(t : ℝ) - (-1)| = (t : ℝ) + 1 := by
          rw [sub_neg_eq_add, abs_of_nonneg (by linarith [t.coe_nonneg])]
        rw [this] at ht1
        have : (t : ℝ) = 0 := by
          rcases le_total (t : ℝ) 1 with hle | hle
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at ht1; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ht1; linarith
        linarith
      · exact h
  have hseg_real : ∀ (y : ℝ) (γ : ℝ → ℝ), IsGeodesicSegment 0 y γ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = s * y := by
    intro y γ hγ s hs
    have h0 : |γ s| = s * |y| := by
      have := hγ.2.2 s hs 0 ⟨le_refl 0, zero_le_one⟩
      simpa [hγ.1, Real.dist_eq, abs_of_nonneg hs.1] using this
    have h1 : |γ s - y| = (1 - s) * |y| := by
      have := hγ.2.2 s hs 1 ⟨zero_le_one, le_refl 1⟩
      simpa [hγ.2.1, Real.dist_eq, abs_sub_comm s 1, abs_of_nonneg (sub_nonneg.mpr hs.2)] using this
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h0 h1
      rcases le_total 0 (γ s) with hgs | hgs
      · rw [abs_of_nonneg hgs] at h0; exact h0
      · rw [abs_of_nonpos hgs] at h0
        rw [abs_of_nonpos (by linarith)] at h1; linarith
    · rw [abs_of_nonpos hy] at h0 h1
      rcases le_total (γ s) 0 with hgs | hgs
      · rw [abs_of_nonpos hgs] at h0; linarith
      · rw [abs_of_nonneg hgs] at h0
        rw [abs_of_nonneg (by linarith)] at h1; linarith
  rcases hxi_formula with hpos | hneg
  · refine ⟨fun n => Multiplicative.ofAdd (n : ℤ), ?_, ?_⟩
    · refine Filter.tendsto_atTop_atTop.mpr fun R => ⟨Nat.ceil R, fun n hn => ?_⟩
      change R ≤ dist (0 : ℝ) (0 + ((n : ℤ) : ℝ))
      rw [zero_add, Real.dist_eq, zero_sub, abs_neg, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg n)]
      exact (Nat.le_ceil R).trans (Nat.cast_le.mpr hn)
    · intro r γ hγ
      rw [hpos r]
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (r : ℝ) + 1) fun n hn => ?_
      have hnr : (r : ℝ) ≤ (n : ℝ) := (Nat.le_ceil (r : ℝ)).trans (by exact_mod_cast (by omega : Nat.ceil (r : ℝ) ≤ n))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hval : (Multiplicative.ofAdd (n : ℤ) : Multiplicative ℤ) • (0 : ℝ) = (n : ℝ) := by
        change (0 : ℝ) + ((n : ℤ) : ℝ) = (n : ℝ); simp
      have hdist : dist (0 : ℝ) ((Multiplicative.ofAdd (n : ℤ)) • (0 : ℝ)) = (n : ℝ) := by
        rw [hval, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn_pos.le]
      have hs : min 1 ((r : ℝ) / dist (0 : ℝ) ((Multiplicative.ofAdd (n : ℤ)) • (0 : ℝ))) = (r : ℝ) / (n : ℝ) := by
        rw [hdist, min_eq_right ((div_le_one hn_pos).mpr hnr)]
      rw [hs, hseg_real _ (γ n) (hγ n) ((r : ℝ) / (n : ℝ)) ⟨div_nonneg r.coe_nonneg hn_pos.le,
        (div_le_one hn_pos).mpr hnr⟩]
      dsimp only
      rw [hval, div_mul_cancel₀ _ hn_pos.ne']
  · refine ⟨fun n => Multiplicative.ofAdd (-(n : ℤ)), ?_, ?_⟩
    · refine Filter.tendsto_atTop_atTop.mpr fun R => ⟨Nat.ceil R, fun n hn => ?_⟩
      change R ≤ dist (0 : ℝ) (0 + ((-(n : ℤ) : ℤ) : ℝ))
      rw [zero_add, Real.dist_eq, zero_sub, Int.cast_neg, Int.cast_natCast, neg_neg,
        abs_of_nonneg (Nat.cast_nonneg n)]
      exact (Nat.le_ceil R).trans (Nat.cast_le.mpr hn)
    · intro r γ hγ
      rw [hneg r]
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (r : ℝ) + 1) fun n hn => ?_
      have hnr : (r : ℝ) ≤ (n : ℝ) := (Nat.le_ceil (r : ℝ)).trans (by exact_mod_cast (by omega : Nat.ceil (r : ℝ) ≤ n))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hval : (Multiplicative.ofAdd (-(n : ℤ)) : Multiplicative ℤ) • (0 : ℝ) = -(n : ℝ) := by
        change (0 : ℝ) + ((-(n : ℤ) : ℤ) : ℝ) = -(n : ℝ); simp
      have hdist : dist (0 : ℝ) ((Multiplicative.ofAdd (-(n : ℤ))) • (0 : ℝ)) = (n : ℝ) := by
        rw [hval, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hn_pos.le]
      have hs : min 1 ((r : ℝ) / dist (0 : ℝ) ((Multiplicative.ofAdd (-(n : ℤ))) • (0 : ℝ))) = (r : ℝ) / (n : ℝ) := by
        rw [hdist, min_eq_right ((div_le_one hn_pos).mpr hnr)]
      rw [hs, hseg_real _ (γ n) (hγ n) ((r : ℝ) / (n : ℝ)) ⟨div_nonneg r.coe_nonneg hn_pos.le,
        (div_le_one hn_pos).mpr hnr⟩]
      dsimp only
      rw [hval]
      field_simp [hn_pos.ne']

/-! ### Spherical-Building Witness: The 3-Ray Metric Tripod `Tripod3` -/

/-- The 3-ray metric tripod `T₃`: an origin glued to three open half-lines `(0, ∞)` indexed by
`Fin 3`. Its visual boundary has 3 points at mutual Tits angle `π`, forming the smallest
0-dimensional thick spherical building. -/
inductive Tripod3 : Type
  | origin : Tripod3
  | ray (arm : Fin 3) (r : ℝ) (hr : 0 < r) : Tripod3

namespace Tripod3

/-- Radial distance from `Tripod3.origin`. -/
def rad : Tripod3 → ℝ
  | origin => 0
  | ray _ r _ => r

lemma rad_nonneg : ∀ x : Tripod3, 0 ≤ x.rad
  | origin => le_refl 0
  | ray _ _ hr => hr.le

/-- Embed `[0, ∞)` into arm `i` (clamping `r ≤ 0` to `origin`). -/
noncomputable def embed (i : Fin 3) (r : ℝ) : Tripod3 :=
  if h : 0 < r then ray i r h else origin

/-- Tree metric distance on `Tripod3`. -/
def tdist : Tripod3 → Tripod3 → ℝ
  | origin, origin => 0
  | origin, ray _ r _ => r
  | ray _ r _, origin => r
  | ray i r _, ray j s _ => if i = j then |r - s| else r + s

lemma tdist_self : ∀ x : Tripod3, tdist x x = 0
  | origin => rfl
  | ray _ r _ => by simp [tdist]

lemma tdist_comm : ∀ x y : Tripod3, tdist x y = tdist y x
  | origin, origin => rfl
  | origin, ray _ _ _ => rfl
  | ray _ _ _, origin => rfl
  | ray i r _, ray j s _ => by
      dsimp [tdist]
      by_cases h : i = j
      · subst h; simp [abs_sub_comm]
      · simp [h, Ne.symm h, add_comm]

lemma tdist_nonneg : ∀ x y : Tripod3, 0 ≤ tdist x y
  | origin, origin => le_refl 0
  | origin, ray _ _ hr => hr.le
  | ray _ _ hr, origin => hr.le
  | ray i r hr, ray j s hs => by
      dsimp [tdist]; split_ifs
      · exact abs_nonneg _
      · linarith

lemma eq_of_tdist_eq_zero : ∀ {x y : Tripod3}, tdist x y = 0 → x = y
  | origin, origin, _ => rfl
  | origin, ray _ _ hr, h => by dsimp [tdist] at h; linarith
  | ray _ _ hr, origin, h => by dsimp [tdist] at h; linarith
  | ray i r hr, ray j s hs, h => by
      dsimp [tdist] at h
      split_ifs at h with hij
      · subst hij
        have hrs : r = s := sub_eq_zero.mp (abs_eq_zero.mp h)
        subst hrs; rfl
      · linarith

lemma tdist_triangle : ∀ x y z : Tripod3, tdist x z ≤ tdist x y + tdist y z
  | origin, origin, origin => by simp [tdist]
  | origin, origin, ray _ _ _ => by simp [tdist]
  | origin, ray _ _ hr, origin => by dsimp [tdist]; linarith
  | origin, ray i r hr, ray j s hs => by
      dsimp [tdist]; split_ifs
      · linarith [neg_abs_le (r - s), le_abs_self (r - s)]
      · linarith
  | ray _ _ _, origin, origin => by simp [tdist]
  | ray i r hr, origin, ray j s hs => by
      dsimp [tdist]; split_ifs
      · exact (abs_sub r s).trans (by rw [abs_of_pos hr, abs_of_pos hs])
      · linarith
  | ray i r hr, ray j s hs, origin => by
      dsimp [tdist]; split_ifs
      · linarith [le_abs_self (r - s)]
      · linarith
  | ray i r hr, ray j s hs, ray k t ht => by
      dsimp [tdist]
      by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k
      · subst hij; subst hjk; simp [abs_sub_le]
      · exact absurd (hij.trans hjk) hik
      · exact absurd (hij.symm.trans hik) hjk
      · subst hij; simp [hik]; linarith [le_abs_self (r - s)]
      · exact absurd (hik.trans hjk.symm) hij
      · subst hjk; simp [hik]; linarith [neg_abs_le (s - t)]
      · subst hik; simp [hij, hjk]
        calc |r - t| ≤ |r| + |t| := abs_sub r t
          _ = r + t := by rw [abs_of_pos hr, abs_of_pos ht]
          _ ≤ r + s + (s + t) := by linarith
      · simp [hij, hjk, hik]; linarith

noncomputable instance instMetricSpace : MetricSpace Tripod3 where
  dist := tdist
  dist_self := tdist_self
  dist_comm := tdist_comm
  dist_triangle := tdist_triangle
  eq_of_dist_eq_zero := fun h => eq_of_tdist_eq_zero h

lemma dist_eq_tdist (x y : Tripod3) : dist x y = tdist x y := rfl

@[simp] lemma dist_origin_origin : dist origin origin = 0 := rfl
@[simp] lemma dist_origin_ray (i : Fin 3) (r : ℝ) (hr : 0 < r) : dist origin (ray i r hr) = r := rfl
@[simp] lemma dist_ray_origin (i : Fin 3) (r : ℝ) (hr : 0 < r) : dist (ray i r hr) origin = r := rfl
@[simp] lemma dist_ray_ray_same (i : Fin 3) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    dist (ray i r hr) (ray i s hs) = |r - s| := by simp [dist_eq_tdist, tdist]
@[simp] lemma dist_ray_ray_ne {i j : Fin 3} (hij : i ≠ j) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    dist (ray i r hr) (ray j s hs) = r + s := by simp [dist_eq_tdist, tdist, hij]

lemma dist_origin (x : Tripod3) : dist origin x = x.rad := by
  cases x <;> rfl

lemma dist_embed_embed_same (i : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (embed i r) (embed i s) = |r - s| := by
  unfold embed
  by_cases h1 : 0 < r <;> by_cases h2 : 0 < s <;> simp only [h1, h2, ↓reduceDIte]
  · exact dist_ray_ray_same i r s h1 h2
  · have hs0 : s = 0 := le_antisymm (not_lt.mp h2) hs
    subst hs0; simp [abs_of_pos h1]
  · have hr0 : r = 0 := le_antisymm (not_lt.mp h1) hr
    subst hr0; simp [abs_of_pos h2]
  · have hr0 : r = 0 := le_antisymm (not_lt.mp h1) hr
    have hs0 : s = 0 := le_antisymm (not_lt.mp h2) hs
    subst hr0; subst hs0; simp

lemma dist_embed_embed_ne {i j : Fin 3} (hij : i ≠ j) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (embed i r) (embed j s) = r + s := by
  unfold embed
  by_cases h1 : 0 < r <;> by_cases h2 : 0 < s <;> simp only [h1, h2, ↓reduceDIte]
  · exact dist_ray_ray_ne hij r s h1 h2
  · have hs0 : s = 0 := le_antisymm (not_lt.mp h2) hs
    subst hs0; simp
  · have hr0 : r = 0 := le_antisymm (not_lt.mp h1) hr
    subst hr0; simp
  · have hr0 : r = 0 := le_antisymm (not_lt.mp h1) hr
    have hs0 : s = 0 := le_antisymm (not_lt.mp h2) hs
    subst hr0; subst hs0; simp

lemma continuous_embed (i : Fin 3) : Continuous (embed i) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun r s => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  unfold embed
  change tdist _ _ ≤ |r - s|
  split_ifs with h1 h2
  · simp [tdist]
  · simp only [tdist]
    have hle : r ≤ r - s := by linarith
    exact hle.trans (le_abs_self _)
  · simp only [tdist]
    have hle : s ≤ -(r - s) := by linarith
    exact hle.trans (neg_le_abs _)
  · simp [tdist]

instance instProperSpace : ProperSpace Tripod3 where
  isCompact_closedBall x R := by
    let M : ℝ := max 0 (x.rad + R)
    let K : Set Tripod3 := {origin} ∪ ⋃ i : Fin 3, embed i '' Set.Icc (0 : ℝ) M
    have hK_comp : IsCompact K :=
      isCompact_singleton.union (isCompact_iUnion fun i => isCompact_Icc.image (continuous_embed i))
    refine hK_comp.of_isClosed_subset Metric.isClosed_closedBall fun y hy => ?_
    have hrad : y.rad ≤ M := by
      have htri : dist origin y ≤ dist origin x + dist x y := dist_triangle origin x y
      rw [dist_origin, dist_origin] at htri
      have hxy : dist x y ≤ R := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy
      exact le_max_of_le_right (by linarith)
    cases y with
    | origin => exact Or.inl rfl
    | ray i r hr =>
      right
      refine Set.mem_iUnion.mpr ⟨i, r, ⟨hr.le, hrad⟩, ?_⟩
      simp only [embed, hr, ↓reduceDIte]

/-- Canonical geodesic segment in `Tripod3`. -/
noncomputable def seg : Tripod3 → Tripod3 → ℝ → Tripod3
  | origin, origin, _ => origin
  | origin, ray j s _, t => embed j (t * s)
  | ray i r _, origin, t => embed i ((1 - t) * r)
  | ray i r _, ray j s _, t =>
      if i = j then embed i ((1 - t) * r + t * s)
      else if t * (r + s) ≤ r then embed i (r - t * (r + s)) else embed j (t * (r + s) - r)

lemma seg_isGeodesicSegment (x y : Tripod3) : IsGeodesicSegment x y (seg x y) := by
  cases x with
  | origin =>
    cases y with
    | origin =>
      refine ⟨rfl, rfl, fun s _ t _ => ?_⟩
      simp [seg]
    | ray j s hs =>
      refine ⟨?_, ?_, fun u hu v hv => ?_⟩
      · simp [seg, embed]
      · simp [seg, embed, hs]
      · dsimp [seg]
        rw [dist_embed_embed_same j (mul_nonneg hu.1 hs.le) (mul_nonneg hv.1 hs.le)]
        change |u * s - v * s| = |u - v| * s
        rw [← sub_mul, abs_mul, abs_of_pos hs]
  | ray i r hr =>
    cases y with
    | origin =>
      refine ⟨?_, ?_, fun u hu v hv => ?_⟩
      · simp [seg, embed, hr]
      · simp [seg, embed]
      · dsimp [seg]
        rw [dist_embed_embed_same i (mul_nonneg (sub_nonneg.mpr hu.2) hr.le)
          (mul_nonneg (sub_nonneg.mpr hv.2) hr.le)]
        change |(1 - u) * r - (1 - v) * r| = |u - v| * r
        rw [show (1 - u) * r - (1 - v) * r = -(u - v) * r by ring, abs_mul, abs_neg, abs_of_pos hr]
    | ray j s hs =>
      by_cases hij : i = j
      · subst hij
        refine ⟨?_, ?_, fun u hu v hv => ?_⟩
        · simp [seg, embed, hr]
        · simp [seg, embed, hs]
        · dsimp [seg]; simp only [ite_true, dist_ray_ray_same]
          rw [dist_embed_embed_same i
            (add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hr.le) (mul_nonneg hu.1 hs.le))
            (add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) hr.le) (mul_nonneg hv.1 hs.le))]
          rw [show (1 - u) * r + u * s - ((1 - v) * r + v * s) = -(u - v) * (r - s) by ring,
            abs_mul, abs_neg]
      · refine ⟨?_, ?_, fun u hu v hv => ?_⟩
        · simp only [seg, hij, ite_false, zero_mul, hr.le, ite_true, sub_zero, embed, hr, ↓reduceDIte]
        · have hnot : ¬ r + s ≤ r := by linarith
          simp only [seg, hij, ite_false, one_mul, hnot, add_sub_cancel_left, embed, hs, ↓reduceDIte]
        · dsimp [seg]; simp only [hij, ite_false, dist_ray_ray_ne hij]
          split_ifs with h1 h2
          · rw [dist_embed_embed_same i (by linarith) (by linarith)]
            rw [show r - u * (r + s) - (r - v * (r + s)) = -(u - v) * (r + s) by ring,
              abs_mul, abs_neg, abs_of_pos (add_pos hr hs)]
          · rw [dist_embed_embed_ne hij (by linarith) (by linarith)]
            have huv : u ≤ v := by nlinarith
            rw [abs_of_nonpos (sub_nonpos.mpr huv)]; ring
          · rw [dist_embed_embed_ne (Ne.symm hij) (by linarith) (by linarith)]
            have hvu : v ≤ u := by nlinarith
            rw [abs_of_nonneg (sub_nonneg.mpr hvu)]; ring
          · rw [dist_embed_embed_same j (by linarith) (by linarith)]
            rw [show u * (r + s) - r - (v * (r + s) - r) = (u - v) * (r + s) by ring,
              abs_mul, abs_of_pos (add_pos hr hs)]

lemma eq_seg_of_isGeodesicSegment {x y : Tripod3} {γ : ℝ → Tripod3}
    (hγ : IsGeodesicSegment x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    γ t = seg x y t := by
  have hd0 : dist (γ t) x = t * dist x y := by
    have := hγ.2.2 t ht 0 ⟨le_refl 0, zero_le_one⟩
    rwa [hγ.1, sub_zero, abs_of_nonneg ht.1] at this
  have hd1 : dist (γ t) y = (1 - t) * dist x y := by
    have := hγ.2.2 t ht 1 ⟨zero_le_one, le_refl 1⟩
    rwa [hγ.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
  cases x with
  | origin =>
    cases y with
    | origin =>
      rw [dist_self, mul_zero] at hd0; exact dist_eq_zero.mp hd0
    | ray j s hs =>
      change tdist (γ t) origin = t * s at hd0
      change tdist (γ t) (ray j s hs) = (1 - t) * s at hd1
      cases hγt : γ t with
      | origin =>
        rw [hγt] at hd0; dsimp [tdist] at hd0
        have ht0 : t = 0 := by nlinarith
        subst ht0; simp [seg, embed]
      | ray k u hu =>
        rw [hγt] at hd0 hd1; dsimp [tdist] at hd0 hd1
        by_cases hkj : k = j
        · subst hkj
          have hu_eq : u = t * s := hd0
          simp only [seg, embed, ← hu_eq, hu, ↓reduceDIte]
        · simp only [hkj, ite_false] at hd1; linarith
  | ray i r hr =>
    cases y with
    | origin =>
      change tdist (γ t) (ray i r hr) = t * r at hd0
      change tdist (γ t) origin = (1 - t) * r at hd1
      cases hγt : γ t with
      | origin =>
        rw [hγt] at hd1; dsimp [tdist] at hd1
        have ht1 : 1 - t = 0 := by nlinarith
        simp [seg, embed, ht1]
      | ray k u hu =>
        rw [hγt] at hd0 hd1; dsimp [tdist] at hd0 hd1
        by_cases hki : k = i
        · subst hki
          have hu_eq : u = (1 - t) * r := hd1
          simp only [seg, embed, ← hu_eq, hu, ↓reduceDIte]
        · simp only [hki, ite_false] at hd0; linarith
    | ray j s hs =>
      by_cases hij : i = j
      · subst hij
        rw [dist_ray_ray_same] at hd0 hd1
        change tdist (γ t) (ray i r hr) = t * |r - s| at hd0
        change tdist (γ t) (ray i s hs) = (1 - t) * |r - s| at hd1
        cases hγt : γ t with
        | origin =>
          rw [hγt] at hd0 hd1; dsimp [tdist] at hd0 hd1
          have : r + s = |r - s| := by linarith
          rcases le_total r s with hle | hle
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at this; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith
        | ray k u hu =>
          rw [hγt] at hd0 hd1; dsimp [tdist] at hd0 hd1
          by_cases hki : k = i
          · subst hki
            simp only [ite_true] at hd0 hd1
            have hu_eq : u = (1 - t) * r + t * s := by
              rcases le_total r s with hle | hle
              · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd0 hd1
                rcases le_total r u with h1 | h1
                · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hd0; linarith
                · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hd0
                  rw [abs_of_nonpos (by linarith)] at hd1; linarith
              · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd0 hd1
                rcases le_total u r with h1 | h1
                · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hd0; linarith
                · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hd0
                  rw [abs_of_nonneg (by linarith)] at hd1; linarith
            simp only [seg, ite_true, embed, ← hu_eq, hu, ↓reduceDIte]
          · simp only [hki, ite_false] at hd0 hd1
            have : (u + r) + (u + s) = |r - s| := by linarith
            rcases le_total r s with hle | hle
            · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at this; linarith
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith
      · rw [dist_ray_ray_ne hij] at hd0 hd1
        change tdist (γ t) (ray i r hr) = t * (r + s) at hd0
        change tdist (γ t) (ray j s hs) = (1 - t) * (r + s) at hd1
        cases hγt : γ t with
        | origin =>
          rw [hγt] at hd0; dsimp [tdist] at hd0
          have htr : t * (r + s) = r := hd0.symm
          simp only [seg, hij, ite_false, htr, le_refl, ite_true, sub_self, embed, lt_irrefl, ↓reduceDIte]
        | ray k u hu =>
          rw [hγt] at hd0 hd1; dsimp [tdist] at hd0 hd1
          by_cases hki : k = i
          · subst hki
            simp only [ite_true, hij, ite_false] at hd0 hd1
            have hle : t * (r + s) ≤ r := by linarith
            have hu_eq : u = r - t * (r + s) := by linarith
            simp only [seg, hij, ite_false, hle, ite_true, embed, ← hu_eq, hu, ↓reduceDIte]
          · by_cases hkj : k = j
            · subst hkj
              simp only [ite_true, hki, ite_false] at hd0 hd1
              have hgt : ¬ t * (r + s) ≤ r := by linarith
              have hu_eq : u = t * (r + s) - r := by linarith
              simp only [seg, hij, ite_false, hgt, embed, ← hu_eq, hu, ↓reduceDIte]
            · simp only [hki, hkj, ite_false] at hd0 hd1; linarith

lemma cat0_tree_alg {a b c t u d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hd : d = |t * (a + b) - u * (a + c)| ∨
      (a ≤ t * (a + b) ∧ a ≤ u * (a + c) ∧ d = t * (a + b) + u * (a + c) - 2 * a)) :
    d ^ 2 ≤ (t ^ 2 - t * u) * (a + b) ^ 2 + (u ^ 2 - t * u) * (a + c) ^ 2 +
      t * u * (b + c) ^ 2 := by
  rcases hd with rfl | ⟨ht', hu', rfl⟩
  · rw [sq_abs]
    have h4 : 0 ≤ 4 * t * u * b * c := by positivity
    nlinarith
  · have h1 : 0 ≤ (1 - u) * (t * (a + b) - a) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - t) * (u * (a + c) - a) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (1 - t) * (1 - u) * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
    nlinarith

/-- `Tripod3` is a CAT(0) space. -/
theorem isCAT0_tripod3 : IsCAT0 Tripod3 := by
  refine ⟨fun x y => ⟨seg x y, seg_isGeodesicSegment x y⟩, ?_⟩
  intro x y z γ η hγ hη t ht u hu
  rw [eq_seg_of_isGeodesicSegment hγ ht, eq_seg_of_isGeodesicSegment hη hu]
  rcases ht with ⟨ht0, ht1⟩
  rcases hu with ⟨hu0, hu1⟩
  set a : ℝ := (dist x y + dist x z - dist y z) / 2
  set b : ℝ := (dist x y + dist y z - dist x z) / 2
  set c : ℝ := (dist x z + dist y z - dist x y) / 2
  have ha : 0 ≤ a := by dsimp only [a]; linarith [dist_triangle y x z, dist_comm y x]
  have hb : 0 ≤ b := by dsimp only [b]; linarith [dist_triangle x y z]
  have hc : 0 ≤ c := by dsimp only [c]; linarith [dist_triangle x z y, dist_comm z y]
  have hab : a + b = dist x y := by dsimp [a, b]; ring
  have hac : a + c = dist x z := by dsimp [a, c]; ring
  have hbc : b + c = dist y z := by dsimp [b, c]; ring
  rw [← hab, ← hac, ← hbc]
  refine cat0_tree_alg ha hb hc ht0 ht1 hu0 hu1 ?_
  rw [hab, hac]
  -- Helper: check all `(x, y, z)` cases on `Tripod3`.
  cases x with
  | origin =>
    cases y with
    | origin =>
      left
      have hseg0 : seg origin origin t = origin := rfl
      rw [hseg0, dist_self, mul_zero, zero_sub, abs_neg]
      have hd := (seg_isGeodesicSegment origin z).2.2 u ⟨hu0, hu1⟩ 0 ⟨le_refl 0, zero_le_one⟩
      rw [(seg_isGeodesicSegment origin z).1, sub_zero, abs_of_nonneg hu0] at hd
      rw [dist_comm, hd, abs_of_nonneg (mul_nonneg hu0 dist_nonneg)]
    | ray j s hs =>
      cases z with
      | origin =>
        left
        have hseg0 : seg origin origin u = origin := rfl
        rw [hseg0, dist_self, mul_zero, sub_zero]
        have hd := (seg_isGeodesicSegment origin (ray j s hs)).2.2 t ⟨ht0, ht1⟩ 0 ⟨le_refl 0, zero_le_one⟩
        rw [(seg_isGeodesicSegment origin (ray j s hs)).1, sub_zero, abs_of_nonneg ht0] at hd
        rw [hd, abs_of_nonneg (mul_nonneg ht0 dist_nonneg)]
      | ray k w hw =>
        dsimp [seg]
        by_cases hjk : j = k
        · subst hjk
          left
          rw [dist_embed_embed_same j (mul_nonneg ht0 hs.le) (mul_nonneg hu0 hw.le)]
        · right
          have ha0 : a = 0 := by
            dsimp [a]; change (s + w - (if j = k then |s - w| else s + w)) / 2 = 0
            simp [hjk]
          rw [ha0, dist_embed_embed_ne hjk (mul_nonneg ht0 hs.le) (mul_nonneg hu0 hw.le)]
          exact ⟨mul_nonneg ht0 hs.le, mul_nonneg hu0 hw.le, by change t * s + u * w = t * s + u * w - 2 * 0; ring⟩
  | ray i r hr =>
    cases y with
    | origin =>
      cases z with
      | origin =>
        left; dsimp [seg]
        rw [dist_embed_embed_same i (mul_nonneg (sub_nonneg.mpr ht1) hr.le)
          (mul_nonneg (sub_nonneg.mpr hu1) hr.le)]
        change |(1 - t) * r - (1 - u) * r| = |t * r - u * r|
        rw [show (1 - t) * r - (1 - u) * r = -(t * r - u * r) by ring, abs_neg]
      | ray k w hw =>
        dsimp [seg]
        by_cases hik : i = k
        · subst hik; simp only [ite_true, dist_ray_ray_same]
          rw [dist_embed_embed_same i (mul_nonneg (sub_nonneg.mpr ht1) hr.le)
            (add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hr.le) (mul_nonneg hu0 hw.le))]
          rcases le_total r w with hrw | hrw
          · right
            have ha0 : a = 0 := by
              dsimp only [a]; simp only [dist_ray_origin, dist_ray_ray_same, dist_origin_ray]
              rw [abs_of_nonpos (sub_nonpos.mpr hrw)]; ring
            rw [ha0]
            refine ⟨mul_nonneg ht0 hr.le, mul_nonneg hu0 (abs_nonneg _), ?_⟩
            rw [abs_of_nonpos (sub_nonpos.mpr hrw)]
            rw [show (1 - t) * r - ((1 - u) * r + u * w) = -(t * r + u * (w - r)) by ring,
              abs_neg, abs_of_nonneg (by nlinarith)]
            ring
          · left
            rw [abs_of_nonneg (sub_nonneg.mpr hrw)]
            rw [show (1 - t) * r - ((1 - u) * r + u * w) = -(t * r - u * (r - w)) by ring, abs_neg]
        · simp only [hik, ite_false, dist_ray_ray_ne hik]
          split_ifs with h1
          · left
            rw [dist_embed_embed_same i (mul_nonneg (sub_nonneg.mpr ht1) hr.le) (by linarith)]
            rw [show (1 - t) * r - (r - u * (r + w)) = -(t * r - u * (r + w)) by ring, abs_neg]
          · left
            rw [dist_embed_embed_ne hik (mul_nonneg (sub_nonneg.mpr ht1) hr.le) (by linarith)]
            rw [abs_of_nonpos (by nlinarith)]; ring
    | ray j s hs =>
      cases z with
      | origin =>
        dsimp [seg]
        by_cases hij : i = j
        · subst hij; simp only [ite_true, dist_ray_ray_same]
          rw [dist_embed_embed_same i
            (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hr.le) (mul_nonneg ht0 hs.le))
            (mul_nonneg (sub_nonneg.mpr hu1) hr.le)]
          rcases le_total r s with hrs | hrs
          · right
            have ha0 : a = 0 := by
              dsimp only [a]; simp only [dist_ray_origin, dist_ray_ray_same]
              rw [abs_of_nonpos (sub_nonpos.mpr hrs)]; ring
            rw [ha0]
            refine ⟨mul_nonneg ht0 (abs_nonneg _), mul_nonneg hu0 hr.le, ?_⟩
            rw [abs_of_nonpos (sub_nonpos.mpr hrs)]
            rw [show (1 - t) * r + t * s - (1 - u) * r = t * (s - r) + u * r by ring,
              abs_of_nonneg (by nlinarith)]
            ring
          · left
            rw [abs_of_nonneg (sub_nonneg.mpr hrs)]
            rw [show (1 - t) * r + t * s - (1 - u) * r = -(t * (r - s) - u * r) by ring, abs_neg]
        · simp only [hij, ite_false, dist_ray_ray_ne hij]
          split_ifs with h1
          · left
            rw [dist_embed_embed_same i (by linarith) (mul_nonneg (sub_nonneg.mpr hu1) hr.le)]
            rw [show r - t * (r + s) - (1 - u) * r = -(t * (r + s) - u * r) by ring, abs_neg]
          · left
            rw [dist_embed_embed_ne (Ne.symm hij) (by linarith) (mul_nonneg (sub_nonneg.mpr hu1) hr.le)]
            rw [abs_of_nonneg (by nlinarith)]; ring
      | ray k w hw =>
        dsimp [seg]
        by_cases hij : i = j <;> by_cases hik : i = k
        · subst hij; subst hik; simp only [ite_true, dist_ray_ray_same]
          rw [dist_embed_embed_same i
            (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hr.le) (mul_nonneg ht0 hs.le))
            (add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hr.le) (mul_nonneg hu0 hw.le))]
          rcases le_total r s with hrs | hrs <;> rcases le_total r w with hrw | hrw
          · left
            rw [abs_of_nonpos (sub_nonpos.mpr hrs), abs_of_nonpos (sub_nonpos.mpr hrw)]
            congr 1; ring
          · right
            have ha0 : a = 0 := by
              dsimp only [a]; simp only [dist_ray_ray_same]
              rw [abs_of_nonpos (sub_nonpos.mpr hrs), abs_of_nonneg (sub_nonneg.mpr hrw),
                abs_of_nonneg (by linarith : 0 ≤ s - w)]; ring
            rw [ha0]
            refine ⟨mul_nonneg ht0 (abs_nonneg _), mul_nonneg hu0 (abs_nonneg _), ?_⟩
            rw [abs_of_nonpos (sub_nonpos.mpr hrs), abs_of_nonneg (sub_nonneg.mpr hrw)]
            rw [show (1 - t) * r + t * s - ((1 - u) * r + u * w) = t * (s - r) + u * (r - w) by ring,
              abs_of_nonneg (by nlinarith)]
            ring
          · right
            have ha0 : a = 0 := by
              dsimp only [a]; simp only [dist_ray_ray_same]
              rw [abs_of_nonneg (sub_nonneg.mpr hrs), abs_of_nonpos (sub_nonpos.mpr hrw),
                abs_of_nonpos (by linarith : s - w ≤ 0)]; ring
            rw [ha0]
            refine ⟨mul_nonneg ht0 (abs_nonneg _), mul_nonneg hu0 (abs_nonneg _), ?_⟩
            rw [abs_of_nonneg (sub_nonneg.mpr hrs), abs_of_nonpos (sub_nonpos.mpr hrw)]
            rw [show (1 - t) * r + t * s - ((1 - u) * r + u * w) = -(t * (r - s) + u * (w - r)) by ring,
              abs_neg, abs_of_nonneg (by nlinarith)]
            ring
          · left
            rw [abs_of_nonneg (sub_nonneg.mpr hrs), abs_of_nonneg (sub_nonneg.mpr hrw)]
            rw [show (1 - t) * r + t * s - ((1 - u) * r + u * w) = -(t * (r - s) - u * (r - w)) by ring,
              abs_neg]
        · subst hij; simp only [ite_true, hik, ite_false, dist_ray_ray_same, dist_ray_ray_ne hik]
          rcases le_total r s with hrs | hrs
          · right
            have ha0 : a = 0 := by
              dsimp only [a]; simp only [dist_ray_ray_same, dist_ray_ray_ne hik]
              rw [abs_of_nonpos (sub_nonpos.mpr hrs)]; ring
            rw [ha0]
            refine ⟨mul_nonneg ht0 (abs_nonneg _), mul_nonneg hu0 (by linarith), ?_⟩
            split_ifs with h1
            · rw [dist_embed_embed_same i
                (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hr.le) (mul_nonneg ht0 hs.le)) (by linarith)]
              rw [abs_of_nonpos (sub_nonpos.mpr hrs),
                show (1 - t) * r + t * s - (r - u * (r + w)) = t * (s - r) + u * (r + w) by ring,
                abs_of_nonneg (by nlinarith)]; ring
            · rw [dist_embed_embed_ne hik
                (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hr.le) (mul_nonneg ht0 hs.le)) (by linarith)]
              rw [abs_of_nonpos (sub_nonpos.mpr hrs)]; ring
          · left
            split_ifs with h1
            · rw [dist_embed_embed_same i
                (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hr.le) (mul_nonneg ht0 hs.le)) (by linarith)]
              rw [abs_of_nonneg (sub_nonneg.mpr hrs),
                show (1 - t) * r + t * s - (r - u * (r + w)) = -(t * (r - s) - u * (r + w)) by ring,
                abs_neg]
            · rw [dist_embed_embed_ne hik
                (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hr.le) (mul_nonneg ht0 hs.le)) (by linarith)]
              rw [abs_of_nonneg (sub_nonneg.mpr hrs), abs_of_nonpos (by nlinarith)]; ring
        · subst hik; simp only [ite_true, hij, ite_false, dist_ray_ray_same, dist_ray_ray_ne hij]
          rcases le_total r w with hrw | hrw
          · right
            have ha0 : a = 0 := by
              dsimp only [a]; simp only [dist_ray_ray_same, dist_ray_ray_ne hij, dist_ray_ray_ne (Ne.symm hij)]
              rw [abs_of_nonpos (sub_nonpos.mpr hrw)]; ring
            rw [ha0]
            refine ⟨mul_nonneg ht0 (by linarith), mul_nonneg hu0 (abs_nonneg _), ?_⟩
            split_ifs with h1
            · rw [dist_embed_embed_same i (by linarith)
                (add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hr.le) (mul_nonneg hu0 hw.le))]
              rw [abs_of_nonpos (sub_nonpos.mpr hrw),
                show r - t * (r + s) - ((1 - u) * r + u * w) = -(t * (r + s) + u * (w - r)) by ring,
                abs_neg, abs_of_nonneg (by nlinarith)]; ring
            · rw [dist_embed_embed_ne (Ne.symm hij) (by linarith)
                (add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hr.le) (mul_nonneg hu0 hw.le))]
              rw [abs_of_nonpos (sub_nonpos.mpr hrw)]; ring
          · left
            split_ifs with h1
            · rw [dist_embed_embed_same i (by linarith)
                (add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hr.le) (mul_nonneg hu0 hw.le))]
              rw [abs_of_nonneg (sub_nonneg.mpr hrw),
                show r - t * (r + s) - ((1 - u) * r + u * w) = -(t * (r + s) - u * (r - w)) by ring,
                abs_neg]
            · rw [dist_embed_embed_ne (Ne.symm hij) (by linarith)
                (add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hr.le) (mul_nonneg hu0 hw.le))]
              rw [abs_of_nonneg (sub_nonneg.mpr hrw), abs_of_nonneg (by nlinarith)]; ring
        · simp only [hij, hik, ite_false, dist_ray_ray_ne hij, dist_ray_ray_ne hik]
          split_ifs with h1 h2
          · left
            rw [dist_embed_embed_same i (by linarith) (by linarith)]
            rw [show r - t * (r + s) - (r - u * (r + w)) = -(t * (r + s) - u * (r + w)) by ring, abs_neg]
          · left
            rw [dist_embed_embed_ne hik (by linarith) (by linarith)]
            rw [abs_of_nonpos (by linarith)]; ring
          · left
            rw [dist_embed_embed_ne (Ne.symm hij) (by linarith) (by linarith)]
            rw [abs_of_nonneg (by linarith)]; ring
          · by_cases hjk : j = k
            · subst hjk
              left
              rw [dist_embed_embed_same j (by linarith) (by linarith)]
              congr 1; ring
            · right
              have ha_eq : a = r := by
                dsimp only [a]; simp only [dist_ray_ray_ne hij, dist_ray_ray_ne hik, dist_ray_ray_ne hjk]; ring
              rw [ha_eq, dist_embed_embed_ne hjk (by linarith) (by linarith)]
              exact ⟨by linarith, by linarith, by ring⟩

/-- The unit-speed geodesic ray going out arm `i : Fin 3` from `Tripod3.origin`. -/
noncomputable def armRay (i : Fin 3) : GeodesicRay Tripod3.origin where
  toFun t := embed i (t : ℝ)
  map_zero' := by simp [embed]
  dist_eq s t := dist_embed_embed_same i s.coe_nonneg t.coe_nonneg

lemma armRay_injective : Function.Injective armRay := by
  intro i j hij
  have h1 := congrArg (fun ξ : GeodesicRay Tripod3.origin => ξ 1) hij
  simp only [armRay, embed, NNReal.coe_one, zero_lt_one, ↓reduceDIte] at h1
  exact Tripod3.ray.inj h1 |>.1

lemma geodesicRay_eq_armRay (ξ : GeodesicRay Tripod3.origin) :
    ∃ i : Fin 3, ξ = armRay i := by
  have hd1 : dist origin (ξ 1) = 1 := by
    have := ξ.dist_eq 0 1
    rw [ξ.map_zero', NNReal.coe_zero, NNReal.coe_one, zero_sub, abs_neg, abs_one] at this
    exact this
  cases h1 : ξ 1 with
  | origin => rw [h1, dist_self] at hd1; norm_num at hd1
  | ray i r hr =>
    refine ⟨i, GeodesicRay.ext (funext fun t => ?_)⟩
    rw [h1] at hd1
    have hr1 : r = 1 := hd1
    subst hr1
    by_cases ht0 : t = 0
    · subst ht0; rw [ξ.map_zero']; simp [armRay, embed]
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm (by exact_mod_cast ht0))
      have hdt0 : dist origin (ξ t) = (t : ℝ) := by
        have := ξ.dist_eq 0 t
        rwa [ξ.map_zero', NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg] at this
      have hdt1 : dist (ξ 1) (ξ t) = |1 - (t : ℝ)| := by
        have := ξ.dist_eq 1 t; rwa [NNReal.coe_one] at this
      rw [h1] at hdt1
      cases hxt : ξ t with
      | origin => rw [hxt, dist_self] at hdt0; linarith
      | ray j s hs =>
        rw [hxt] at hdt0 hdt1
        have hst : s = (t : ℝ) := hdt0
        subst hst
        by_cases hij : i = j
        · subst hij; simp only [armRay, embed, ht_pos, ↓reduceDIte]
        · change (if i = j then |1 - (t : ℝ)| else 1 + (t : ℝ)) = |1 - (t : ℝ)| at hdt1
          simp only [hij, ite_false] at hdt1
          rcases le_total 1 (t : ℝ) with hle | hle
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdt1; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdt1; linarith

lemma titsAngle_armRay (i j : Fin 3) :
    titsAngle (armRay i) (armRay j) = if i = j then 0 else Real.pi := by
  unfold titsAngle
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ite_false]
    have h1 : ∀ t : Set.Ioi (0 : ℝ),
        dist (armRay i ⟨t.1, t.2.le⟩) (armRay j ⟨t.1, t.2.le⟩) / (2 * t.1) = 1 := fun t => by
      have ht : 0 < t.1 := t.2
      change dist (embed i t.1) (embed j t.1) / (2 * t.1) = 1
      rw [dist_embed_embed_ne hij ht.le ht.le]
      field_simp [ht.ne']; ring
    simp_rw [h1]
    have hne : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
    rw [ciSup_const, Real.arcsin_one]
    ring

open Classical in
lemma titsAngle_tripod3_cases (ξ η : GeodesicRay Tripod3.origin) :
    titsAngle ξ η = if ξ = η then 0 else Real.pi := by
  obtain ⟨i, rfl⟩ := geodesicRay_eq_armRay ξ
  obtain ⟨j, rfl⟩ := geodesicRay_eq_armRay η
  rw [titsAngle_armRay]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, armRay_injective.ne hij]

lemma titsAngle_tripod3_triangle (ξ η ζ : GeodesicRay Tripod3.origin) :
    titsAngle ξ ζ ≤ titsAngle ξ η + titsAngle η ζ := by
  classical
  rw [titsAngle_tripod3_cases, titsAngle_tripod3_cases, titsAngle_tripod3_cases]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  by_cases h1 : ξ = ζ
  · subst h1; simp only [ite_true]; split_ifs <;> linarith
  · by_cases h2 : ξ = η
    · subst h2; simp only [h1, ite_true, ite_false]; linarith
    · by_cases h3 : η = ζ
      · subst h3; simp only [h1, ite_true, ite_false]; linarith
      · simp only [h1, h2, h3, ite_false]; linarith

/-! ### Dimension-1 Orthogonal Geometry (`S⁰ ⊂ ℝ¹`, `W = O(1) = {±1}`) -/

private noncomputable def ePlus : SphereVec 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private noncomputable def eMinus : SphereVec 1 :=
  ⟨-ePlus.1, by simp [ePlus.2]⟩

private lemma ePlus_ne_eMinus : ePlus ≠ eMinus := by
  intro h
  have h0 := congrArg (fun u : SphereVec 1 => u.1 0) h
  simp [ePlus, eMinus] at h0
  linarith

private lemma sphereVec1_cases (u : SphereVec 1) : u = ePlus ∨ u = eMinus := by
  have hnorm : |u.1 0| = 1 := by
    have h := u.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at h
    simpa [Real.sqrt_sq_eq_abs] using h
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h | h
  · left; apply Subtype.ext; ext i; fin_cases i; simp [ePlus, h]
  · right; apply Subtype.ext; ext i; fin_cases i; simp [eMinus, ePlus, h]

private lemma sphereDist1_cases (u v : SphereVec 1) :
    sphereDist u v = if u = v then 0 else Real.pi := by
  rcases sphereVec1_cases u with rfl | rfl <;> rcases sphereVec1_cases v with rfl | rfl
  · simp [sphereDist, ePlus]
  · simp only [ePlus_ne_eMinus, ite_false]
    unfold sphereDist eMinus
    simp [inner_neg_right, ePlus.2]
  · simp only [ePlus_ne_eMinus.symm, ite_false]
    unfold sphereDist eMinus
    simp [inner_neg_left, ePlus.2]
  · simp only [ite_true, sphereDist, real_inner_self_eq_norm_sq, eMinus.2, one_pow, Real.arccos_one]

private noncomputable def negIso1 :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearIsometryEquiv.neg ℝ

private lemma orth1_cases (w : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    w = 1 ∨ w = negIso1 := by
  have hnorm : ‖w ePlus.1‖ = 1 := by rw [w.norm_map, ePlus.2]
  rcases sphereVec1_cases ⟨w ePlus.1, hnorm⟩ with h | h
  · left
    ext v i; fin_cases i
    have hv : v = (v 0) • ePlus.1 := by ext j; fin_cases j; simp [ePlus]
    have h1 : w ePlus.1 = ePlus.1 := congrArg Subtype.val h
    conv_lhs => rw [hv]
    rw [map_smul, h1]; simp [ePlus]
  · right
    ext v i; fin_cases i
    have hv : v = (v 0) • ePlus.1 := by ext j; fin_cases j; simp [ePlus]
    have h1 : w ePlus.1 = -ePlus.1 := congrArg Subtype.val h
    conv_lhs => rw [hv]
    rw [map_smul, h1]; simp [negIso1, ePlus]

private lemma negIso1_ne_one : negIso1 ≠ 1 := by
  intro h
  have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) => f ePlus.1 0) h
  simp [negIso1, ePlus] at h0
  linarith

private lemma negIso1_mul_self : negIso1 * negIso1 = 1 := by
  ext v i; simp [negIso1]

/-- The Tits boundary `(∂Tripod3, titsAngle)` is a thick spherical building (dimension 0,
`d = 1`, `W = O(1) = {±1}`, 3 boundary points at mutual angle `π`). -/
theorem isThickSphericalBuilding_tripod3 :
    IsThickSphericalBuilding (GeodesicRay Tripod3.origin) titsAngle := by
  let W : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) := ⊤
  let A : Set (SphereVec 1 → GeodesicRay Tripod3.origin) := {ι | ι ePlus ≠ ι eMinus}
  refine ⟨1, W, A, le_refl 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, titsAngle_tripod3_triangle⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hsub : (Set.univ : Set W) ⊆ {1, ⟨negIso1, trivial⟩} := by
        intro w _
        rcases orth1_cases w.1 with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      exact Set.finite_univ_iff.mp ((Set.toFinite ({1, ⟨negIso1, trivial⟩} : Set W)).subset hsub)
    · apply le_antisymm _ le_top
      intro w _
      rcases orth1_cases w with rfl | rfl
      · exact Subgroup.one_mem _
      · refine Subgroup.subset_closure ⟨trivial, ePlus.1, ?_, fun v => ?_⟩
        · intro h0; have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h0
          simp [ePlus] at this
        · ext i; fin_cases i
          have hinner : inner ℝ v ePlus.1 = v 0 := by
            simp [ePlus, EuclideanSpace.inner_single_right]
          rw [hinner, ePlus.2, one_pow, div_one]
          simp [negIso1, ePlus]; ring
    · intro v hv
      have h := hv negIso1 trivial
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
      simp [negIso1] at h0
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      change v 0 = 0; linarith
  · refine ⟨fun u => if u = ePlus then armRay 0 else armRay 1, ?_⟩
    change (if ePlus = ePlus then armRay 0 else armRay 1) ≠ (if eMinus = ePlus then armRay 0 else armRay 1)
    simp [ePlus_ne_eMinus.symm, armRay_injective.ne (by decide : (0 : Fin 3) ≠ 1)]
  · intro ι hι u v
    change ι ePlus ≠ ι eMinus at hι
    classical
    rw [titsAngle_tripod3_cases, sphereDist1_cases]
    rcases sphereVec1_cases u with rfl | rfl <;> rcases sphereVec1_cases v with rfl | rfl
    · simp
    · simp [ePlus_ne_eMinus, hι]
    · simp [ePlus_ne_eMinus.symm, Ne.symm hι]
    · simp
  · intro ι hι w _
    change ι ePlus ≠ ι eMinus at hι
    change ι (applyOrth w ePlus) ≠ ι (applyOrth w eMinus)
    rcases orth1_cases w with rfl | rfl
    · simpa [applyOrth] using hι
    · have h1 : applyOrth negIso1 ePlus = eMinus := by apply Subtype.ext; rfl
      have h2 : applyOrth negIso1 eMinus = ePlus := by apply Subtype.ext; simp [applyOrth, negIso1, eMinus]
      rw [h1, h2]; exact Ne.symm hι
  · intro ι₁ hι₁ ι₂ hι₂
    change ι₁ ePlus ≠ ι₁ eMinus at hι₁
    refine ⟨?_, ?_⟩
    · intro u hu v hv hne t ht w ⟨c, hc, hw⟩
      rcases sphereVec1_cases u with rfl | rfl <;> rcases sphereVec1_cases v with rfl | rfl
      · rcases sphereVec1_cases w with rfl | rfl
        · exact hu
        · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hw
          simp [ePlus, eMinus] at h0; nlinarith
      · exact absurd (by simp [eMinus]) hne
      · exact absurd (by simp [eMinus]) hne
      · rcases sphereVec1_cases w with rfl | rfl
        · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hw
          simp [ePlus, eMinus] at h0; nlinarith
        · exact hu
    · by_cases hpp : ι₁ ePlus = ι₂ ePlus
      · refine ⟨1, trivial, fun u hu => ?_⟩
        rcases sphereVec1_cases u with rfl | rfl
        · simpa [applyOrth] using hpp.symm
        · rcases hu with ⟨v, hv⟩
          rcases sphereVec1_cases v with rfl | rfl
          · exact absurd (hpp.trans hv) hι₁
          · simpa [applyOrth] using hv
      · by_cases hpm : ι₁ ePlus = ι₂ eMinus
        · refine ⟨negIso1, trivial, fun u hu => ?_⟩
          rcases sphereVec1_cases u with rfl | rfl
          · have h1 : applyOrth negIso1 ePlus = eMinus := by apply Subtype.ext; rfl
            rw [h1]; exact hpm.symm
          · rcases hu with ⟨v, hv⟩
            rcases sphereVec1_cases v with rfl | rfl
            · have h2 : applyOrth negIso1 eMinus = ePlus := by
                apply Subtype.ext; simp [applyOrth, negIso1, eMinus]
              rw [h2]; exact hv
            · exact absurd (hpm.trans hv) hι₁
        · by_cases hmp : ι₁ eMinus = ι₂ ePlus
          · refine ⟨negIso1, trivial, fun u hu => ?_⟩
            rcases sphereVec1_cases u with rfl | rfl
            · rcases hu with ⟨v, hv⟩
              rcases sphereVec1_cases v with rfl | rfl
              · exact absurd hv.symm hpp
              · exact absurd hv.symm hpm
            · have h2 : applyOrth negIso1 eMinus = ePlus := by
                apply Subtype.ext; simp [applyOrth, negIso1, eMinus]
              rw [h2]; exact hmp.symm
          · refine ⟨1, trivial, fun u hu => ?_⟩
            rcases sphereVec1_cases u with rfl | rfl
            · rcases hu with ⟨v, hv⟩
              rcases sphereVec1_cases v with rfl | rfl
              · exact absurd hv.symm hpp
              · exact absurd hv.symm hpm
            · rcases hu with ⟨v, hv⟩
              rcases sphereVec1_cases v with rfl | rfl
              · exact absurd hv.symm hmp
              · simpa [applyOrth] using hv
  · intro x y
    obtain ⟨i, rfl⟩ := geodesicRay_eq_armRay x
    obtain ⟨j, rfl⟩ := geodesicRay_eq_armRay y
    by_cases hij : i = j
    · subst hij
      let k : Fin 3 := if i = 0 then 1 else 0
      have hik : i ≠ k := by fin_cases i <;> decide
      refine ⟨fun u => if u = ePlus then armRay i else armRay k, ?_,
        ⟨ePlus, by simp⟩, ⟨ePlus, by simp⟩⟩
      change (if ePlus = ePlus then armRay i else armRay k) ≠ (if eMinus = ePlus then armRay i else armRay k)
      simp [ePlus_ne_eMinus.symm, armRay_injective.ne hik]
    · refine ⟨fun u => if u = ePlus then armRay i else armRay j, ?_,
        ⟨ePlus, by simp⟩, ⟨eMinus, by simp [ePlus_ne_eMinus.symm]⟩⟩
      change (if ePlus = ePlus then armRay i else armRay j) ≠ (if eMinus = ePlus then armRay i else armRay j)
      simp [ePlus_ne_eMinus.symm, armRay_injective.ne hij]
  · intro ι hι v₀ hv₀ α hα Δ P _
    have hΔ_eq : modelChamber W v₀ = {v₀} := by
      ext u
      simp only [modelChamber, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hu
        have hwall : IsWallNormal W v₀.1 := by
          refine ⟨fun h0 => by have := v₀.2; rw [h0, norm_zero] at this; norm_num at this,
            negIso1, trivial, fun v => ?_⟩
          rcases sphereVec1_cases v₀ with rfl | rfl <;>
          · ext i; fin_cases i
            simp [negIso1, ePlus, eMinus, EuclideanSpace.inner_single_right]; ring
        have hpos : 0 ≤ inner ℝ v₀.1 v₀.1 := by rw [real_inner_self_eq_norm_sq, v₀.2]; norm_num
        have hu_pos := hu v₀.1 hwall hpos
        rcases sphereVec1_cases v₀ with rfl | rfl <;> rcases sphereVec1_cases u with rfl | rfl
        · rfl
        · simp [eMinus, inner_neg_left, ePlus.2] at hu_pos; norm_num at hu_pos
        · simp [eMinus, inner_neg_right, ePlus.2] at hu_pos; norm_num at hu_pos
        · rfl
      · rintro rfl; exact fun _ _ h => h
    have hP_empty : (modelChamber W v₀ ∩ {u : SphereVec 1 | inner ℝ u.1 α = 0}) = ∅ := by
      rw [hΔ_eq]; ext u; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hv₀ α hα
    let ι₁ : SphereVec 1 → GeodesicRay Tripod3.origin := fun u => if u = v₀ then armRay 0 else armRay 1
    let ι₂ : SphereVec 1 → GeodesicRay Tripod3.origin := fun u => if u = v₀ then armRay 1 else armRay 2
    let ι₃ : SphereVec 1 → GeodesicRay Tripod3.origin := fun u => if u = v₀ then armRay 2 else armRay 0
    have hι_mem : ∀ a b : Fin 3, a ≠ b → (fun u : SphereVec 1 => if u = v₀ then armRay a else armRay b) ∈ A := by
      intro a b hab
      change (if ePlus = v₀ then armRay a else armRay b) ≠ (if eMinus = v₀ then armRay a else armRay b)
      rcases sphereVec1_cases v₀ with rfl | rfl
      · simp [ePlus_ne_eMinus.symm, armRay_injective.ne hab]
      · simp [ePlus_ne_eMinus, armRay_injective.ne hab.symm]
    refine ⟨ι₁, hι_mem 0 1 (by decide), ι₂, hι_mem 1 2 (by decide), ι₃, hι_mem 2 0 (by decide),
      by dsimp [P]; rw [hP_empty, Set.image_empty]; exact Set.empty_subset _,
      by dsimp [P]; rw [hP_empty, Set.image_empty]; exact Set.empty_subset _,
      by dsimp [P]; rw [hP_empty, Set.image_empty]; exact Set.empty_subset _, ?_, ?_, ?_⟩
    · dsimp [Δ]; rw [hΔ_eq, Set.image_singleton, Set.image_singleton]
      simp [ι₁, ι₂, armRay_injective.ne (by decide : (0 : Fin 3) ≠ 1)]
    · dsimp [Δ]; rw [hΔ_eq, Set.image_singleton, Set.image_singleton]
      simp [ι₁, ι₃, armRay_injective.ne (by decide : (0 : Fin 3) ≠ 2)]
    · dsimp [Δ]; rw [hΔ_eq, Set.image_singleton, Set.image_singleton]
      simp [ι₂, ι₃, armRay_injective.ne (by decide : (1 : Fin 3) ≠ 2)]

/-- `SphericalBuildingWeylTheory` holds unconditionally on `(∂Tripod3, titsAngle)` — witnessing
simultaneous joint consistency of `IsCAT0`, `ProperSpace`, `IsThickSphericalBuilding`, and every
clause of `SphericalBuildingWeylTheory`. -/
theorem sphericalBuildingWeylTheory_tripod3 :
    SphericalBuildingWeylTheory (GeodesicRay Tripod3.origin) titsAngle := by
  intro d W A hA
  -- Step 1: Any Kleiner–Leeb atlas on a 3-point space forces `d = 1`.
  have hd : d = 1 := by
    by_contra hne
    have hd2 : 2 ≤ d := by have := hA.1; omega
    obtain ⟨ι, hι⟩ := hA.2.2.1
    have hι_inj : Function.Injective ι := by
      intro u v huv
      have h0 : sphereDist u v = 0 := by
        rw [← hA.2.2.2.1 ι hι u v, huv, titsAngle_tripod3_cases]; simp
      have hc : inner ℝ u.1 v.1 = 1 := by
        have h1 : |inner ℝ u.1 v.1| ≤ 1 := by
          calc |inner ℝ u.1 v.1| ≤ ‖u.1‖ * ‖v.1‖ := abs_real_inner_le_norm u.1 v.1
            _ = 1 := by rw [u.2, v.2, mul_one]
        have := Real.cos_arccos (abs_le.mp h1).1 (abs_le.mp h1).2
        unfold sphereDist at h0; rw [h0, Real.cos_zero] at this; exact this.symm
      have hsq : ‖u.1 - v.1‖ ^ 2 = 0 := by rw [norm_sub_sq_real, u.2, v.2, hc]; ring
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    let u0 : SphereVec d := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    let u1 : SphereVec d := ⟨EuclideanSpace.single ⟨0, by omega⟩ (-1), by simp⟩
    let u2 : SphereVec d := ⟨EuclideanSpace.single ⟨1, by omega⟩ 1, by simp⟩
    let u3 : SphereVec d := ⟨EuclideanSpace.single ⟨1, by omega⟩ (-1), by simp⟩
    let us : Fin 4 → SphereVec d := ![u0, u1, u2, u3]
    have hus_inj : Function.Injective us := by
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals try rfl
      all_goals exfalso
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u0, u1] at h; linarith
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u0, u2] at h
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u0, u3] at h
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u0, u1] at h; linarith
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u1, u2] at h
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u1, u3] at h
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u0, u2] at h
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u1, u2] at h
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨1, by omega⟩) hab
        simp [us, u2, u3] at h; linarith
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u0, u3] at h
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨0, by omega⟩) hab
        simp [us, u1, u3] at h
      · have h := congrArg (fun v : SphereVec d => v.1 ⟨1, by omega⟩) hab
        simp [us, u2, u3] at h; linarith
    let f : Fin 4 → Fin 3 := fun k => Classical.choose (geodesicRay_eq_armRay (ι (us k)))
    have hf_inj : Function.Injective f := by
      intro a b hab
      have ha := Classical.choose_spec (geodesicRay_eq_armRay (ι (us a)))
      have hb := Classical.choose_spec (geodesicRay_eq_armRay (ι (us b)))
      exact hus_inj (hι_inj (ha.trans ((congrArg armRay hab).trans hb.symm)))
    have hcard := Fintype.card_le_of_injective f hf_inj
    norm_num at hcard
  subst hd
  -- Step 2: `W = ⊤` (contains `negIso1` since `W` fixes no nonzero vector).
  have hneg_mem : negIso1 ∈ W := by
    by_contra hnot
    have hall1 : ∀ w ∈ W, w = 1 := fun w hw =>
      (orth1_cases w).resolve_right fun h => hnot (h ▸ hw)
    have hfix : ePlus.1 = 0 := hA.2.1.2.2 ePlus.1 fun w hw => by rw [hall1 w hw]; rfl
    have := ePlus.2; rw [hfix, norm_zero] at this; norm_num at this
  let s₀ : W := ⟨negIso1, hneg_mem⟩
  have hs₀_ne : s₀ ≠ 1 := fun h => negIso1_ne_one (congrArg Subtype.val h)
  have hs₀_sq : s₀ * s₀ = 1 := Subtype.ext negIso1_mul_self
  have hW_cases : ∀ w : W, w = 1 ∨ w = s₀ := fun w => by
    rcases orth1_cases w.1 with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  -- Step 3: `v₀ = ePlus`, `Δ = {ePlus}`, `M = CoxeterMatrix A₁`, `cs : CoxeterSystem M W`.
  have hv₀_reg : IsRegularVec W ePlus := by
    intro α ⟨hα0, _⟩ hinner
    apply hα0; ext i; fin_cases i
    simpa [ePlus, EuclideanSpace.inner_single_left] using hinner
  let Δ := modelChamber W ePlus
  have hΔ_eq : Δ = {ePlus} := by
    ext u
    simp only [Δ, modelChamber, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hu
      have hwall : IsWallNormal W ePlus.1 := by
        refine ⟨fun h0 => by have := ePlus.2; rw [h0, norm_zero] at this; norm_num at this,
          negIso1, hneg_mem, fun v => ?_⟩
        ext i; fin_cases i
        simp [negIso1, ePlus, EuclideanSpace.inner_single_right]; ring
      have hu_pos := hu ePlus.1 hwall (by rw [real_inner_self_eq_norm_sq, ePlus.2]; norm_num)
      rcases sphereVec1_cases u with rfl | rfl
      · rfl
      · simp [eMinus, inner_neg_left, ePlus.2] at hu_pos; norm_num at hu_pos
    · rintro rfl; exact fun _ _ h => h
  have hΔ_sub : Subsingleton Δ := ⟨fun a b => by
    apply Subtype.ext
    have ha : a.1 = ePlus := by simpa [hΔ_eq] using a.2
    have hb : b.1 = ePlus := by simpa [hΔ_eq] using b.2
    exact ha.trans hb.symm⟩
  let t : Δ := ⟨ePlus, by rw [hΔ_eq]; exact Set.mem_singleton _⟩
  let M : CoxeterMatrix (Fin 1) :=
    { M := fun _ _ => 1
      isSymm := by ext i j; rfl
      diagonal := fun _ => rfl
      off_diagonal := fun i j hij => absurd (Subsingleton.elim i j) hij }
  let φ : M.Group →* W := M.toCoxeterSystem.lift
    ⟨fun _ => s₀, fun i j => by
      fin_cases i; fin_cases j
      change (s₀ * s₀) ^ 1 = 1
      rw [pow_one, hs₀_sq]⟩
  have hφ_simple : φ (M.simple 0) = s₀ := by
    change M.toCoxeterSystem.lift _ (M.toCoxeterSystem.simple 0) = s₀
    exact M.toCoxeterSystem.lift_apply_simple _ 0
  have hMg_cases : ∀ x : M.Group, x = 1 ∨ x = M.simple 0 := by
    intro x
    obtain ⟨ω, -, hω⟩ := M.toCoxeterSystem.exists_isReduced x
    rw [hω]
    suffices ∀ ω' : List (Fin 1), M.toCoxeterSystem.wordProd ω' = 1 ∨
        M.toCoxeterSystem.wordProd ω' = M.simple 0 from this ω
    intro ω'
    induction ω' with
    | nil => left; exact M.toCoxeterSystem.wordProd_nil
    | cons i tail ih =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [M.toCoxeterSystem.wordProd_cons]
      rcases ih with h | h
      · right; rw [h, mul_one]; rfl
      · left; rw [h]; exact M.toCoxeterSystem.simple_mul_simple_self 0
  have hMs_ne : M.simple 0 ≠ 1 := fun h => hs₀_ne (by rw [← hφ_simple, h, map_one])
  classical
  let ψ : W →* M.Group :=
    { toFun := fun w => if w = 1 then 1 else M.simple 0
      map_one' := by simp
      map_mul' := fun a b => by
        rcases hW_cases a with rfl | rfl <;> rcases hW_cases b with rfl | rfl
        · simp
        · simp [hs₀_ne]
        · simp [hs₀_ne]
        · simp only [hs₀_ne, ite_false, hs₀_sq, ite_true]
          exact (M.toCoxeterSystem.simple_mul_simple_self 0).symm }
  let eW : W ≃* M.Group :=
    { toFun := ψ
      invFun := φ
      left_inv := fun w => by
        rcases hW_cases w with rfl | rfl
        · simp [ψ]
        · simp [ψ, hs₀_ne, hφ_simple]
      right_inv := fun x => by
        rcases hMg_cases x with rfl | rfl
        · simp [ψ]
        · simp [hφ_simple, ψ, hs₀_ne]
      map_mul' := ψ.map_mul }
  let cs : CoxeterSystem M W := ⟨eW⟩
  have hcs_simple : cs.simple 0 = s₀ := by
    change eW.symm (M.simple 0) = s₀
    exact hφ_simple
  let Ch := BuildingChambers A Δ
  let θ : GeodesicRay Tripod3.origin → Δ := fun _ => t
  let δ : Ch → Ch → W := fun C D => if C = D then 1 else s₀
  -- Step 4: Every `Ch` has the form `{x}` for a unique `x : GeodesicRay origin`, and all 3 rays appear.
  have hCh_sing : ∀ C : Ch, ∃ x : GeodesicRay Tripod3.origin, C.1 = {x} := by
    rintro ⟨S, ι, hι, rfl⟩
    exact ⟨ι ePlus, by change ι '' Δ = {ι ePlus}; rw [hΔ_eq, Set.image_singleton]⟩
  have hray_in_Ch : ∀ x : GeodesicRay Tripod3.origin, ({x} : Set (GeodesicRay Tripod3.origin)) ∈ Ch := by
    intro x
    obtain ⟨ι, hι, ⟨u, hu⟩, _⟩ := hA.2.2.2.2.2.2.1 x x
    rcases sphereVec1_cases u with rfl | rfl
    · exact ⟨ι, hι, by rw [hΔ_eq, Set.image_singleton, hu]⟩
    · refine ⟨fun v => ι (applyOrth negIso1 v), hA.2.2.2.2.1 ι hι negIso1 hneg_mem, ?_⟩
      rw [hΔ_eq, Set.image_singleton]
      have h1 : applyOrth negIso1 ePlus = eMinus := by apply Subtype.ext; rfl
      rw [h1, hu]
  have hCh_three : ∀ C : Ch, ∃ D₁ D₂ : Ch, D₁ ≠ C ∧ D₂ ≠ C ∧ D₁ ≠ D₂ := by
    intro C
    obtain ⟨x, hx⟩ := hCh_sing C
    obtain ⟨i, rfl⟩ := geodesicRay_eq_armRay x
    let j : Fin 3 := if i = 0 then 1 else 0
    let k : Fin 3 := if i = 2 then 1 else 2
    have hij : j ≠ i := by fin_cases i <;> decide
    have hik : k ≠ i := by fin_cases i <;> decide
    have hjk : j ≠ k := by fin_cases i <;> decide
    refine ⟨⟨{armRay j}, hray_in_Ch _⟩, ⟨{armRay k}, hray_in_Ch _⟩, ?_, ?_, ?_⟩
    · intro h; have := congrArg Subtype.val h; rw [hx, Set.singleton_eq_singleton_iff] at this
      exact hij (armRay_injective this)
    · intro h; have := congrArg Subtype.val h; rw [hx, Set.singleton_eq_singleton_iff] at this
      exact hik (armRay_injective this)
    · intro h; have := congrArg Subtype.val h; rw [Set.singleton_eq_singleton_iff] at this
      exact hjk (armRay_injective this)
  -- Step 5: Verify all 21 clauses of `SphericalBuildingWeylTheory`!
  refine ⟨ePlus, hv₀_reg, t, id, M, cs, θ, δ,
    hv₀_reg, ?_, fun _ => rfl, fun _ _ => rfl, ?_, inferInstance,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [Subsingleton.elim u t, Subsingleton.elim v t, real_inner_self_eq_norm_sq, ePlus.2]; norm_num
  · intro w s
    rw [Subsingleton.elim s t]
    rcases hW_cases w with rfl | rfl
    · exact ⟨le_refl _, fun _ => rfl⟩
    · have hlt : inner ℝ ePlus.1 (applyOrth s₀.1 ePlus).1 = -1 := by
        simp [applyOrth, s₀, negIso1, inner_neg_right, ePlus.2]
      have h1 : inner ℝ ePlus.1 ePlus.1 = 1 := by rw [real_inner_self_eq_norm_sq, ePlus.2]; norm_num
      exact ⟨by linarith, fun h => by linarith⟩
  · intro x y
    change sphereDist t.1 t.1 ≤ titsAngle x y
    rw [sphereDist1_cases]; simp only [ite_true]
    rw [titsAngle_tripod3_cases]; split_ifs <;> linarith [Real.pi_pos]
  · intro ι _ u
    rcases sphereVec1_cases u with rfl | rfl
    · exact ⟨1, Subgroup.one_mem W, rfl⟩
    · exact ⟨negIso1, hneg_mem, by apply Subtype.ext; change ePlus.1 = negIso1 eMinus.1; simp [negIso1, eMinus]⟩
  · intro _ _ u; exact Subsingleton.elim _ _
  · intro _ _ _; exact Subsingleton.elim _ _
  · intro C D ⟨x, ⟨hxC, hxD⟩, _⟩
    obtain ⟨a, ha⟩ := hCh_sing C
    obtain ⟨b, hb⟩ := hCh_sing D
    rw [ha] at hxC; rw [hb] at hxD
    apply Subtype.ext; rw [ha, hb, ← Set.mem_singleton_iff.mp hxC, Set.mem_singleton_iff.mp hxD]
  · intro C D
    dsimp [δ]; split_ifs with h
    · simp [h]
    · simp [h, hs₀_ne]
  · intro C D E i hDE
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [hcs_simple] at hDE ⊢
    have hDneE : D ≠ E := by intro h; subst h; simp [δ, hs₀_ne.symm] at hDE
    dsimp [δ]
    by_cases hCD : C = D <;> by_cases hCE : C = E
    · exact absurd (hCD.symm.trans hCE) hDneE
    · left; simp [hCD, hDneE]
    · left; simp [hCE, hDneE.symm, hs₀_sq]
    · right; simp [hCD, hCE]
  · intro C D E i hnd hDE
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [hcs_simple] at hDE ⊢
    have hCD : C = D := by
      by_contra hne
      have hδ : δ C D = cs.simple 0 := by simp [δ, hne, hcs_simple]
      apply hnd
      rw [hδ, cs.isRightDescent_iff, cs.simple_mul_simple_self 0, cs.length_one, cs.length_simple]
    subst hCD
    rw [hDE]; simp [δ]
  · intro C D i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [hcs_simple]
    obtain ⟨D₁, D₂, h1, h2, h12⟩ := hCh_three D
    by_cases hCD : C = D
    · subst hCD; exact ⟨D₁, by simp [δ, h1.symm], by simp [δ, h1.symm]⟩
    · exact ⟨C, by simp [δ, Ne.symm hCD], by simp [δ, hCD, hs₀_sq]⟩
  · intro C i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [hcs_simple]
    obtain ⟨D₁, D₂, h1, h2, h12⟩ := hCh_three C
    exact ⟨D₁, D₂, h1, h2, h12, by simp [δ, h1.symm], by simp [δ, h2.symm]⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    left; refine ⟨rfl, fun C D => ?_⟩
    rw [hcs_simple]; dsimp [δ]; split_ifs <;> simp
  · intro J hJ
    have hJ_empty : J = ∅ := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h0; apply hJ; ext j
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      simp [h0]
    refine ⟨t, fun C D hCD x hx _ => ?_⟩
    rw [hJ_empty, Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hCD
    have hEq : C = D := by by_contra hne; simp [δ, hne, hs₀_ne] at hCD
    rwa [← hEq]
  · intro w₀ hw₀ C D
    have hw₀_eq : w₀ = s₀ := by
      rcases hW_cases w₀ with rfl | rfl
      · have h1 := hw₀ (cs.simple 0)
        rw [cs.length_one, cs.length_simple] at h1; omega
      · rfl
    rw [hw₀_eq]
    obtain ⟨a, ha⟩ := hCh_sing C
    obtain ⟨b, hb⟩ := hCh_sing D
    constructor
    · intro hCD x hx _ y hy _
      have hne : C ≠ D := by intro h; subst h; simp [δ, hs₀_ne.symm] at hCD
      have hab : a ≠ b := fun h => hne (Subtype.ext (by rw [ha, hb, h]))
      rw [ha] at hx; rw [hb] at hy
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, titsAngle_tripod3_cases]
      simp [hab]
    · intro hall
      have hpi := hall a (by rw [ha]; exact Set.mem_singleton a) rfl
        b (by rw [hb]; exact Set.mem_singleton b) rfl
      have hab : a ≠ b := by
        intro h; subst h; rw [titsAngle_tripod3_cases] at hpi; simp [Real.pi_ne_zero.symm] at hpi
      have hne : C ≠ D := fun h => hab (Set.singleton_eq_singleton_iff.mp (ha.symm.trans ((congrArg Subtype.val h).trans hb)))
      simp [δ, hne]
  · intro ξ ι hι
    have hι_ne : ι ePlus ≠ ι eMinus := by
      intro heq
      have h0 := hA.2.2.2.1 ι hι ePlus eMinus
      rw [heq, titsAngle_tripod3_cases, sphereDist1_cases] at h0
      simp [ePlus_ne_eMinus, Real.pi_ne_zero.symm] at h0
    let Antσ := {u : SphereVec 1 | titsAngle ξ (ι u) = Real.pi}
    have hAnt_ne : Antσ.Nonempty := by
      by_cases hp : ξ = ι ePlus
      · refine ⟨eMinus, ?_⟩
        change titsAngle ξ (ι eMinus) = Real.pi
        rw [hp, titsAngle_tripod3_cases]; simp [hι_ne]
      · refine ⟨ePlus, ?_⟩
        change titsAngle ξ (ι ePlus) = Real.pi
        rw [titsAngle_tripod3_cases]; simp [hp]
    refine ⟨hAnt_ne, fun u => ?_⟩
    have : Nonempty Antσ := hAnt_ne.to_subtype
    have hbd : BddBelow (Set.range fun a : Antσ => sphereDist u a.1) :=
      ⟨0, by rintro _ ⟨a, rfl⟩; exact Real.arccos_nonneg _⟩
    by_cases hxu : ξ = ι u
    · conv_lhs => rw [hxu, titsAngle_tripod3_cases]
      simp only [ite_true]
      have hall_pi : ∀ a : Antσ, sphereDist u a.1 = Real.pi := by
        intro a
        have ha_ne : u ≠ a.1 := by
          intro h
          have h1 : titsAngle ξ (ι a.1) = Real.pi := a.2
          rw [hxu, ← h, titsAngle_tripod3_cases] at h1
          simp [Real.pi_ne_zero.symm] at h1
        rw [sphereDist1_cases]
        exact ite_eq_right_iff.mpr fun h => absurd h ha_ne
      simp_rw [hall_pi]; rw [ciInf_const, sub_self]
    · have hxu_pi : titsAngle ξ (ι u) = Real.pi := by
        rw [titsAngle_tripod3_cases]; simp [hxu]
      rw [hxu_pi]
      have hu_in : u ∈ Antσ := hxu_pi
      have hinf0 : (⨅ a : Antσ, sphereDist u a.1) = 0 := by
        apply le_antisymm
        · calc (⨅ a : Antσ, sphereDist u a.1) ≤ sphereDist u u := ciInf_le hbd ⟨u, hu_in⟩
            _ = 0 := by rw [sphereDist1_cases]; simp
        · exact le_ciInf fun a => Real.arccos_nonneg _
      rw [hinf0, sub_zero]
  · intro φ _
    refine ⟨fun C => ?_, Equiv.refl Δ, fun _ _ => rfl, fun _ => Subsingleton.elim _ _, ?_⟩
    · obtain ⟨x, hx⟩ := hCh_sing C
      rw [hx, Set.image_singleton]
      exact hray_in_Ch (φ x)
    · intro _ C D hC hD
      obtain ⟨a, ha⟩ := hCh_sing C
      obtain ⟨b, hb⟩ := hCh_sing D
      dsimp [δ]
      have hiff : (⟨φ '' C.1, hC⟩ : Ch) = ⟨φ '' D.1, hD⟩ ↔ C = D := by
        constructor
        · intro h
          have h1 : φ '' C.1 = φ '' D.1 := congrArg Subtype.val h
          rw [ha, hb, Set.image_singleton, Set.image_singleton, Set.singleton_eq_singleton_iff] at h1
          exact Subtype.ext (by rw [ha, hb, φ.injective h1])
        · rintro rfl; rfl
      by_cases hCD : C = D
      · simp [hCD]
      · have hne : (⟨φ '' C.1, hC⟩ : Ch) ≠ ⟨φ '' D.1, hD⟩ := fun h => hCD (hiff.mp h)
        simp [hCD, hne]

end Tripod3

end WeakTitsCAT0
