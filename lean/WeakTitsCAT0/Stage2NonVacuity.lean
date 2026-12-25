-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Stage2Defs
public import WeakTitsCAT0.NonVacuity
public import WeakTitsCAT0.Proofs.MainTheorems

/-!
# Concrete Predicate Non-Vacuity Witnesses (Sections 2, 4, and 5)

Concrete witnesses showing that the individual Section 2, 4, and 5 predicates (`IsCocompactAction`,
`IsMinimalAction`, `IsIrreducibleMetric`, `IsRankOneIsometry`, `PreservesFlat`,
`IsNontrivialSphericalJoin`, `TitsDiameterLeThreePiHalves`, `HasAmenableClosure`,
`IsTransverseSpace`) are non-vacuous and distinguish positive from negative examples:
- `Multiplicative ℤ` acting by translations on `ℝ`: cocompact, minimal, unbounded, rank-one
  translation (`Multiplicative.ofAdd (1 : ℤ)`), preserves a `1`-flat, and irreducible;
- `EuclideanSpace ℝ (Fin 2)` (`ℝ²`): its Tits boundary `(∂ℝ², ∠_T)` satisfies
  `IsNontrivialSphericalJoin` (with `A = {±e₀}`, `B = {±e₁}`) and `TitsDiameterLeThreePiHalves`,
  and its transverse space along the horizontal `e₀`-ray is `ℝ`;
- `⊥ ≤ Is(ℝ)` satisfies the hardened `HasAmenableClosure` / `IsAmenableTopGroup`;
- `Tripod3`: its Tits boundary does NOT satisfy `IsNontrivialSphericalJoin` (any two distinct
  rays have Tits angle `π ≠ π/2`).
(Note: these witness individual predicates; they do not construct global instances of the
universally quantified external literature structures.)
-/

@[expose] public section

namespace WeakTitsCAT0.Stage2NonVacuity

open WeakTitsCAT0
open scoped BoundedContinuousFunction

/-- `Multiplicative ℤ` acts cocompactly on `ℝ`. -/
theorem isCocompactAction_multInt_real : IsCocompactAction (Multiplicative ℤ) ℝ :=
  ⟨isGeometricAction_multInt_real.2.1, isGeometricAction_multInt_real.2.2.2⟩

/-- `ℝ` is unbounded. -/
theorem not_isBounded_real : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := by
  rw [Metric.isBounded_iff]
  push Not
  intro C
  refine ⟨0, Set.mem_univ _, max (C + 1) 1, Set.mem_univ _, ?_⟩
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
  exact lt_of_lt_of_le (lt_add_one C) (le_max_left _ _)

/-- `Multiplicative ℤ` acts minimally on `ℝ` (every nonempty closed geodesically convex
`ℤ`-invariant subset of `ℝ` is all of `ℝ`). -/
theorem isMinimalAction_multInt_real : IsMinimalAction (Multiplicative ℤ) ℝ := by
  intro C hne _ hcvx hinv
  rcases hne with ⟨x₀, hx₀⟩
  ext x
  simp only [Set.mem_univ, iff_true]
  let n₁ : ℤ := ⌊x - x₀⌋
  let n₂ : ℤ := ⌈x - x₀⌉
  have h1 : (n₁ : ℝ) ≤ x - x₀ := Int.floor_le (x - x₀)
  have h2 : x - x₀ ≤ (n₂ : ℝ) := Int.le_ceil (x - x₀)
  have hx1 : x₀ + (n₁ : ℝ) ∈ C := by
    have h := hinv (Multiplicative.ofAdd n₁) x₀ hx₀
    change x₀ + ((Multiplicative.toAdd (Multiplicative.ofAdd n₁) : ℤ) : ℝ) ∈ C at h
    simpa using h
  have hx2 : x₀ + (n₂ : ℝ) ∈ C := by
    have h := hinv (Multiplicative.ofAdd n₂) x₀ hx₀
    change x₀ + ((Multiplicative.toAdd (Multiplicative.ofAdd n₂) : ℤ) : ℝ) ∈ C at h
    simpa using h
  have hle1 : x₀ + (n₁ : ℝ) ≤ x := by linarith
  have hle2 : x ≤ x₀ + (n₂ : ℝ) := by linarith
  by_cases heq : x₀ + (n₁ : ℝ) = x₀ + (n₂ : ℝ)
  · have : x = x₀ + (n₁ : ℝ) := by linarith
    rwa [this]
  · have hlt : x₀ + (n₁ : ℝ) < x₀ + (n₂ : ℝ) := lt_of_le_of_ne (hle1.trans hle2) heq
    let a := x₀ + (n₁ : ℝ)
    let b := x₀ + (n₂ : ℝ)
    let γ : ℝ → ℝ := fun t => a + t * (b - a)
    have hγ : IsGeodesicSegment a b γ := by
      refine ⟨by simp [γ], by simp [γ], fun s _ t _ => ?_⟩
      simp only [γ, Real.dist_eq]
      have : a + s * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) := by ring
      rw [this, abs_mul, abs_sub_comm a b]
    let t : ℝ := (x - a) / (b - a)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      have hpos : 0 < b - a := sub_pos.mpr hlt
      exact ⟨div_nonneg (sub_nonneg.mpr hle1) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩
    have hγt : γ t = x := by
      dsimp only [γ, t]
      have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hne]
      ring
    rw [← hγt]
    exact hcvx a hx1 b hx2 γ hγ t ht_mem

/-- The translation `+1` in `Multiplicative ℤ` is a rank-one isometry of `ℝ` (the line `id`
cannot bound a flat half-plane in `ℝ`). -/
theorem isRankOneIsometry_multInt_one :
    IsRankOneIsometry ℝ (Multiplicative.ofAdd (1 : ℤ)) := by
  refine ⟨id, ⟨fun s t => by simp [Real.dist_eq], ?_⟩, 1, zero_lt_one, fun t => ?_⟩
  · rintro ⟨f, hf_dist, hf_zero⟩
    have h0 : dist (f (0, 1)) (f (0, 0)) = 1 := by rw [hf_dist]; simp
    have h1 : dist (f (0, 1)) (f (1, 0)) = Real.sqrt 2 := by rw [hf_dist]; norm_num
    have hneg : dist (f (0, 1)) (f (-1, 0)) = Real.sqrt 2 := by rw [hf_dist]; norm_num
    rw [hf_zero 0] at h0
    rw [hf_zero 1] at h1
    rw [hf_zero (-1)] at hneg
    simp only [id_eq, Real.dist_eq, sub_zero] at h0 h1 hneg
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h0 with hpos | hneg_val
    · rw [hpos] at h1
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      norm_num at h1; linarith
    · rw [hneg_val] at hneg
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      norm_num at hneg; linarith
  · change t + ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℤ) : ℝ) = t + 1
    simp

/-- `Tripod3` does NOT have a nontrivial spherical join Tits boundary (all distinct rays are at
Tits angle `π`, whereas a spherical join requires pairs at angle `π/2`). -/
theorem not_isNontrivialSphericalJoin_tripod3 :
    ¬ IsNontrivialSphericalJoin (GeodesicRay Tripod3.origin) titsAngle := by
  rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, _, joinPt, h0, hpi2, _, hcos⟩
  have hcos_ab := hcos ⟨a, ha⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨b, hb⟩
    ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
    ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩
  rw [h0, hpi2] at hcos_ab
  simp only [Real.cos_zero, Real.cos_pi_div_two, Real.sin_zero, Real.sin_pi_div_two,
    mul_zero, zero_mul, add_zero] at hcos_ab
  have hab : titsAngle a b = 0 ∨ titsAngle a b = Real.pi := by
    rw [Tripod3.titsAngle_tripod3_cases]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hab with hzero | hpi
  · rw [hzero, Real.cos_zero] at hcos_ab; norm_num at hcos_ab
  · rw [hpi, Real.cos_pi] at hcos_ab; norm_num at hcos_ab

/-- `Multiplicative ℤ` preserves the `1`-flat `ℝ` inside `ℝ`. -/
theorem preservesFlat_multInt_real : PreservesFlat (Multiplicative ℤ) ℝ := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun v => v 0
  refine ⟨1, f, ?_, ?_⟩
  · intro u v
    simp only [f, edist_dist]
    congr 1
    rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  · intro g x _
    exact ⟨EuclideanSpace.single 0 (g • x), by simp [f]⟩

/-- `ℝ` is irreducible as an `ℓ²` metric product. -/
theorem isIrreducibleMetric_real : IsIrreducibleMetric ℝ := by
  rintro ⟨Y₁, Y₂, hM₁, hM₂, ⟨a₁, b₁, hab₁⟩, ⟨a₂, b₂, hab₂⟩, Φ, hΦ⟩
  have h1 : 0 < dist a₁ b₁ := dist_pos.mpr hab₁
  have h2 : 0 < dist a₂ b₂ := dist_pos.mpr hab₂
  let p00 := Φ (a₁, a₂)
  let p10 := Φ (b₁, a₂)
  let p01 := Φ (a₁, b₂)
  let p11 := Φ (b₁, b₂)
  have d1 : |p10 - p00| = dist a₁ b₁ := by
    rw [← Real.dist_eq, hΦ]; simp [dist_comm, Real.sqrt_sq h1.le]
  have d3 : |p11 - p10| = dist a₂ b₂ := by
    rw [← Real.dist_eq, hΦ]; simp [dist_comm, Real.sqrt_sq h2.le]
  have ddiag : |p11 - p00| = Real.sqrt (dist a₁ b₁ ^ 2 + dist a₂ b₂ ^ 2) := by
    rw [← Real.dist_eq, hΦ]; simp [dist_comm]
  have hsq : (p11 - p00) ^ 2 = dist a₁ b₁ ^ 2 + dist a₂ b₂ ^ 2 := by
    have := congrArg (· ^ 2) ddiag
    rw [sq_abs, Real.sq_sqrt (by positivity)] at this
    exact this
  have hsq1 : (p10 - p00) ^ 2 = dist a₁ b₁ ^ 2 := by rw [← sq_abs, d1]
  have hsq2 : (p11 - p10) ^ 2 = dist a₂ b₂ ^ 2 := by rw [← sq_abs, d3]
  have hprod : (p11 - p10) * (p10 - p00) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with hz | hz
  · rw [hz, abs_zero] at d3; linarith
  · rw [hz, abs_zero] at d1; linarith

/-- The Tits boundary of `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) is a nontrivial spherical join
(`A = {±e₀}`, `B = {±e₁}`). -/
theorem isNontrivialSphericalJoin_euclid2 :
    IsNontrivialSphericalJoin (GeodesicRay (0 : EuclideanSpace ℝ (Fin 2))) titsAngle := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let dirRay (u : E2) (hu : ‖u‖ = 1) : GeodesicRay (0 : E2) :=
    { toFun := fun t => (t : ℝ) • u
      map_zero' := by simp
      dist_eq := fun s t => by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one] }
  have hray_linear : ∀ ξ : GeodesicRay (0 : E2),
      ‖ξ 1‖ = 1 ∧ ∀ t : NNReal, ξ t = (t : ℝ) • ξ 1 := by
    intro ξ
    have hnorm1 : ‖ξ 1‖ = 1 := by
      have := ξ.dist_eq 1 0
      rw [ξ.map_zero', dist_zero_right] at this
      simpa using this
    refine ⟨hnorm1, fun t => ?_⟩
    have hnt : ‖ξ t‖ = (t : ℝ) := by
      have := ξ.dist_eq t 0
      rw [ξ.map_zero', dist_zero_right] at this
      simpa [abs_of_nonneg t.2] using this
    have hdiff : ‖ξ t - ξ 1‖ = |(t : ℝ) - 1| := by
      rw [← dist_eq_norm, ξ.dist_eq]; simp
    have hinner : inner ℝ (ξ t) (ξ 1) = (t : ℝ) := by
      have h1 : ‖ξ t - ξ 1‖ ^ 2 = ‖ξ t‖ ^ 2 - 2 * inner ℝ (ξ t) (ξ 1) + ‖ξ 1‖ ^ 2 :=
        norm_sub_sq_real (ξ t) (ξ 1)
      rw [hdiff, sq_abs, hnt, hnorm1] at h1
      linarith
    have hzero : ‖ξ t - (t : ℝ) • ξ 1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg t),
        hnt, hnorm1, inner_smul_right, hinner]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hcos_tits : ∀ ξ η : GeodesicRay (0 : E2),
      Real.cos (titsAngle ξ η) = inner ℝ (ξ 1) (η 1) := by
    intro ξ η
    obtain ⟨hξ1, hξl⟩ := hray_linear ξ
    obtain ⟨hη1, hηl⟩ := hray_linear η
    have hratio : ∀ t : Set.Ioi (0 : ℝ),
        dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) = ‖ξ 1 - η 1‖ / 2 := by
      intro t
      let r : NNReal := ⟨t.1, t.2.le⟩
      change dist (ξ r) (η r) / (2 * (r : ℝ)) = ‖ξ 1 - η 1‖ / 2
      rw [hξl r, hηl r, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have htr : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (NNReal.coe_nonneg r)
      rw [htr]
      have ht : (r : ℝ) ≠ 0 := t.2.ne'
      field_simp [ht]
    have hsup : (⨆ t : Set.Ioi (0 : ℝ),
        dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) = ‖ξ 1 - η 1‖ / 2 := by
      simp_rw [hratio]
      exact ciSup_const
    have hcos_eq : Real.cos (titsAngle ξ η) = 1 - 2 * (‖ξ 1 - η 1‖ / 2) ^ 2 := by
      unfold titsAngle
      rw [hsup, Real.cos_two_mul']
      have hbd : -1 ≤ ‖ξ 1 - η 1‖ / 2 ∧ ‖ξ 1 - η 1‖ / 2 ≤ 1 := by
        constructor
        · linarith [norm_nonneg (ξ 1 - η 1)]
        · have : ‖ξ 1 - η 1‖ ≤ ‖ξ 1‖ + ‖η 1‖ := norm_sub_le _ _
          linarith
      rw [Real.sin_arcsin hbd.1 hbd.2]
      have hcs : Real.cos (Real.arcsin (‖ξ 1 - η 1‖ / 2)) ^ 2 = 1 - (‖ξ 1 - η 1‖ / 2) ^ 2 := by
        rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith)]
      linarith
    rw [hcos_eq]
    have hnorm_sq : ‖ξ 1 - η 1‖ ^ 2 = 2 - 2 * inner ℝ (ξ 1) (η 1) := by
      rw [norm_sub_sq_real, hξ1, hη1]; ring
    nlinarith
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₁]
  have hne₀ : ‖-e₀‖ = 1 := by rw [norm_neg]; exact he₀
  have hne₁ : ‖-e₁‖ = 1 := by rw [norm_neg]; exact he₁
  have he₀e₁ : inner ℝ e₀ e₁ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁]
  let r0p := dirRay e₀ he₀
  let r0m := dirRay (-e₀) hne₀
  let r1p := dirRay e₁ he₁
  let r1m := dirRay (-e₁) hne₁
  let A : Set (GeodesicRay (0 : E2)) := {r0p, r0m}
  let B : Set (GeodesicRay (0 : E2)) := {r1p, r1m}
  have horth : ∀ (a : A) (b : B), inner ℝ (a.1 1) (b.1 1) = 0 := by
    intro a b
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;>
      rw [ha, hb] <;> simp [r0p, r0m, r1p, r1m, dirRay, he₀e₁]
  refine ⟨A, B, ⟨r0p, Or.inl rfl⟩, ⟨r1p, Or.inl rfl⟩,
    fun x y => ⟨Boundary.titsAngle_nonneg x y, Boundary.titsAngle_le_pi x y⟩, ?_⟩
  let joinPt : A → B → Set.Icc (0 : ℝ) (Real.pi / 2) → GeodesicRay (0 : E2) :=
    fun a b t => dirRay (Real.cos t.1 • a.1 1 + Real.sin t.1 • b.1 1) (by
      have ha1 : ‖a.1 1‖ = 1 := (hray_linear a.1).1
      have hb1 : ‖b.1 1‖ = 1 := (hray_linear b.1).1
      have hsq : ‖Real.cos t.1 • a.1 1 + Real.sin t.1 • b.1 1‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, ha1, hb1, mul_one, mul_one,
          inner_smul_left, inner_smul_right, horth a b]
        simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero]
        exact Real.cos_sq_add_sin_sq t.1
      nlinarith [norm_nonneg (Real.cos t.1 • a.1 1 + Real.sin t.1 • b.1 1)])
  refine ⟨joinPt, ?_, ?_, ?_, ?_⟩
  · intro a b
    ext t
    have h1 := (hray_linear a.1).2 t
    simp [joinPt, dirRay, h1]
  · intro a b
    ext t
    have h1 := (hray_linear b.1).2 t
    simp [joinPt, dirRay, h1]
  · intro ξ
    obtain ⟨hξ1, hξl⟩ := hray_linear ξ
    let x := ξ 1 0
    let y := ξ 1 1
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have hsq : ‖ξ 1‖ ^ 2 = 1 := by rw [hξ1]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, x, y, Real.norm_eq_abs, sq_abs] using hsq
    let a : A := if 0 ≤ x then ⟨r0p, Or.inl rfl⟩ else ⟨r0m, Or.inr rfl⟩
    let b : B := if 0 ≤ y then ⟨r1p, Or.inl rfl⟩ else ⟨r1m, Or.inr rfl⟩
    let tval : ℝ := Real.arccos |x|
    have habs_x : |x| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg x, by nlinarith [sq_abs x]⟩
    have ht_mem : tval ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr habs_x.1⟩
    refine ⟨a, b, ⟨tval, ht_mem⟩, ?_⟩
    have hcos_t : Real.cos tval = |x| := Real.cos_arccos (by linarith [habs_x.1]) habs_x.2
    have hsin_t : Real.sin tval = |y| := by
      rw [Real.sin_arccos]
      have : 1 - |x| ^ 2 = |y| ^ 2 := by rw [sq_abs, sq_abs]; linarith
      rw [this, Real.sqrt_sq (abs_nonneg y)]
    have ha0 : a.1 1 0 = if 0 ≤ x then 1 else -1 := by
      dsimp only [a]; split_ifs
      · simp [r0p, dirRay, e₀]
      · simp only [r0m, dirRay, NNReal.coe_one, one_smul]; change -(e₀ 0) = -1; simp [e₀]
    have ha1 : a.1 1 1 = 0 := by
      dsimp only [a]; split_ifs
      · simp [r0p, dirRay, e₀]
      · simp only [r0m, dirRay, NNReal.coe_one, one_smul]; change -(e₀ 1) = 0; simp [e₀]
    have hb0 : b.1 1 0 = 0 := by
      dsimp only [b]; split_ifs
      · simp [r1p, dirRay, e₁]
      · simp only [r1m, dirRay, NNReal.coe_one, one_smul]; change -(e₁ 0) = 0; simp [e₁]
    have hb1 : b.1 1 1 = if 0 ≤ y then 1 else -1 := by
      dsimp only [b]; split_ifs
      · simp [r1p, dirRay, e₁]
      · simp only [r1m, dirRay, NNReal.coe_one, one_smul]; change -(e₁ 1) = -1; simp [e₁]
    have hvec : Real.cos tval • a.1 1 + Real.sin tval • b.1 1 = ξ 1 := by
      ext i
      fin_cases i
      · change Real.cos tval * (a.1 1 0) + Real.sin tval * (b.1 1 0) = x
        rw [hcos_t, ha0, hb0, mul_zero, add_zero]
        by_cases hx : 0 ≤ x
        · simp [hx, abs_of_nonneg hx]
        · simp [hx, abs_of_neg (not_le.mp hx)]
      · change Real.cos tval * (a.1 1 1) + Real.sin tval * (b.1 1 1) = y
        rw [hsin_t, ha1, hb1, mul_zero, zero_add]
        by_cases hy : 0 ≤ y
        · simp [hy, abs_of_nonneg hy]
        · simp [hy, abs_of_neg (not_le.mp hy)]
    ext t
    rw [hξl t]
    simp [joinPt, dirRay, hvec]
  · intro a₁ a₂ b₁ b₂ t₁ t₂
    rw [hcos_tits, hcos_tits, hcos_tits]
    simp only [joinPt, dirRay, NNReal.coe_one, one_smul]
    have hba : inner ℝ (b₁.1 1) (a₂.1 1) = 0 := by
      rw [real_inner_comm]; exact horth a₂ b₁
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      horth a₁ b₂, hba]
    simp only [conj_trivial, mul_zero, add_zero, zero_add]
    ring

/-- `ℝ²` satisfies `TitsDiameterLeThreePiHalves` (every pair of boundary rays is joined by at most
three angular legs of length `≤ π/2`, via `±e₀` and `±e₁`). -/
theorem titsDiameterLeThreePiHalves_euclid2 :
    TitsDiameterLeThreePiHalves (0 : EuclideanSpace ℝ (Fin 2)) := by
  rcases isNontrivialSphericalJoin_euclid2 with
    ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hbd, joinPt, h0, hpi2, hsurj, hcos⟩
  have hcos_le_pi_div_two : ∀ x y : GeodesicRay (0 : EuclideanSpace ℝ (Fin 2)),
      0 ≤ Real.cos (titsAngle x y) → titsAngle x y ≤ Real.pi / 2 := by
    intro x y hnonneg
    by_contra hlt
    push Not at hlt
    have hle : titsAngle x y ≤ Real.pi := (hbd x y).2
    have hneg : Real.cos (titsAngle x y) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [Real.pi_pos])
    linarith
  intro x y
  rcases hsurj x with ⟨ax, bx, tx, rfl⟩
  rcases hsurj y with ⟨ay, by_, ty, rfl⟩
  refine ⟨ax.1, by_.1, ?_, ?_, ?_⟩
  · apply hcos_le_pi_div_two
    have h := hcos ax ax bx bx tx ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
    rw [h0] at h
    simp only [Real.cos_zero, Real.sin_zero, mul_zero, add_zero, mul_one,
      Boundary.titsAngle_self] at h
    rw [h]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [tx.2.1, Real.pi_pos], tx.2.2⟩
  · apply hcos_le_pi_div_two
    have h := hcos ax ay bx by_ ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
      ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩
    rw [h0, hpi2] at h
    simp only [Real.cos_zero, Real.cos_pi_div_two, Real.sin_zero, Real.sin_pi_div_two,
      mul_zero, zero_mul, add_zero] at h
    linarith
  · apply hcos_le_pi_div_two
    have h := hcos ay ay by_ by_ ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩ ty
    rw [hpi2] at h
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add,
      Boundary.titsAngle_self, Real.cos_zero, mul_one] at h
    rw [h]
    exact Real.sin_nonneg_of_nonneg_of_le_pi ty.2.1 (by linarith [ty.2.2, Real.pi_pos])

/-- The trivial subgroup `⊥ ≤ Is(ℝ)` has amenable closure (witnessing the hardened
`IsAmenableTopGroup` and `HasAmenableClosure` predicates). -/
theorem hasAmenableClosure_bot_real : HasAmenableClosure (⊥ : Subgroup (ℝ ≃ᵢ ℝ)) := by
  let : TopologicalSpace (ℝ ≃ᵢ ℝ) := isometryCompactOpenTopology ℝ
  have : IsTopologicalGroup (ℝ ≃ᵢ ℝ) := Stage2.isometryCompactOpen_isTopologicalGroup ℝ
  have hcl : ((⊥ : Subgroup (ℝ ≃ᵢ ℝ)) : Set (ℝ ≃ᵢ ℝ)) =
      closure ((⊥ : Subgroup (ℝ ≃ᵢ ℝ)) : Set (ℝ ≃ᵢ ℝ)) := by
    have : T2Space (ℝ ≃ᵢ ℝ) := by
      have hind : Topology.IsInducing (fun φ : ℝ ≃ᵢ ℝ => (⟨φ, φ.continuous⟩ : C(ℝ, ℝ))) := ⟨rfl⟩
      have hinj : Function.Injective (fun φ : ℝ ≃ᵢ ℝ => (⟨φ, φ.continuous⟩ : C(ℝ, ℝ))) := by
        intro φ ψ h
        ext x
        exact congrFun (congrArg DFunLike.coe h) x
      exact T2Space.of_injective_continuous hinj hind.continuous
    exact isClosed_singleton.closure_eq.symm
  refine ⟨⊥, hcl, inferInstance, ?_⟩
  let m : ((⊥ : Subgroup (ℝ ≃ᵢ ℝ)) →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨m, rfl, fun f hf => hf 1, fun h f _ => ?_⟩
  change f (h⁻¹ * 1) = f 1
  have hh : h = 1 := Subtype.ext h.2
  simp [hh]

/-- Concrete witness of the hardened `IsTransverseSpace` (including isometricity of `actY'`):
the transverse space of `ℝ²` at the horizontal ray `t ↦ (t, 0)` is `ℝ` via projection onto the
second coordinate, with the trivial subgroup action. -/
theorem isTransverseSpace_euclid2_e0 :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let e₀ : E2 := EuclideanSpace.single 0 1
    let ξ : GeodesicRay (0 : E2) :=
      { toFun := fun t => (t : ℝ) • e₀
        map_zero' := by simp
        dist_eq := fun s t => by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
          have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
          rw [he₀, mul_one] }
    let H := (⊥ : Subgroup (E2 ≃ᵢ E2))
    let actR : MulAction H ℝ :=
      { smul := fun _ y => y
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl }
    IsTransverseSpace (0 : E2) ξ (isometrySubgroupMulAction H) actR := by
  intro E2 e₀ ξ H actR
  have hray_asymp : ∀ (x : E2) (rx : GeodesicRay x),
      (∃ C : ℝ, ∀ t : NNReal, dist (rx t) (ξ t) ≤ C) →
      ∀ t : NNReal, rx t = x + (t : ℝ) • e₀ := by
    intro x rx ⟨C, hC⟩
    -- First show `rx` is a Euclidean straight ray `rx t = x + t • u` with `u = rx 1 - x`, `‖u‖ = 1`.
    let u : E2 := rx 1 - x
    have hu1 : ‖u‖ = 1 := by
      have h := rx.dist_eq 1 0
      rw [rx.map_zero', dist_eq_norm] at h
      simpa [u] using h
    have hlin : ∀ t : NNReal, rx t = x + (t : ℝ) • u := by
      intro t
      have hnt : ‖rx t - x‖ = (t : ℝ) := by
        have h := rx.dist_eq t 0
        rw [rx.map_zero', dist_eq_norm] at h
        simpa [abs_of_nonneg (NNReal.coe_nonneg t)] using h
      have hdiff : ‖(rx t - x) - u‖ = |(t : ℝ) - 1| := by
        have : (rx t - x) - u = rx t - rx 1 := by simp [u]
        rw [this, ← dist_eq_norm, rx.dist_eq]; simp
      have hinner : inner ℝ (rx t - x) u = (t : ℝ) := by
        have h1 := norm_sub_sq_real (rx t - x) u
        rw [hdiff, sq_abs, hnt, hu1] at h1
        linarith
      have hzero : ‖(rx t - x) - (t : ℝ) • u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (NNReal.coe_nonneg t), hnt, hu1, inner_smul_right, hinner]
        ring
      have hsub : rx t - x = (t : ℝ) • u :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
      exact eq_add_of_sub_eq' hsub
    -- Now `‖x + t • u - t • e₀‖ ≤ C` for all `t` forces `u = e₀`.
    have hue₀ : u = e₀ := by
      by_contra hne
      have hpos : 0 < ‖u - e₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let T : ℝ := (max C 0 + ‖x‖ + 1) / ‖u - e₀‖
      have hT_pos : 0 < T := div_pos (by linarith [le_max_right C 0, norm_nonneg x]) hpos
      let t : NNReal := ⟨T, hT_pos.le⟩
      have h1 : ‖(t : ℝ) • (u - e₀)‖ ≤ C + ‖x‖ := by
        have htri : ‖(t : ℝ) • (u - e₀)‖ ≤ ‖(x + (t : ℝ) • u) - (t : ℝ) • e₀‖ + ‖x‖ := by
          have heq : (t : ℝ) • (u - e₀) = ((x + (t : ℝ) • u) - (t : ℝ) • e₀) - x := by
            rw [smul_sub]; abel
          rw [heq]
          exact norm_sub_le _ _
        have hdist : ‖(x + (t : ℝ) • u) - (t : ℝ) • e₀‖ ≤ C := by
          rw [← hlin t, ← dist_eq_norm]
          exact hC t
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg t)] at h1
      have hprod : (t : ℝ) * ‖u - e₀‖ = max C 0 + ‖x‖ + 1 := by
        change T * ‖u - e₀‖ = _
        dsimp only [T]
        exact div_mul_cancel₀ _ hpos.ne'
      linarith [le_max_left C 0]
    intro t
    rw [hlin t, hue₀]
  let π : E2 → ℝ := fun v => v 1
  refine ⟨π, ?_, inferInstance, fun _ => isometry_id, ?_, ?_⟩
  · have hsurj : Function.Surjective π := fun y =>
      ⟨EuclideanSpace.single 1 y, by simp [π]⟩
    rw [hsurj.range_eq]
    exact dense_univ
  · intro x y rx ry hrx hry
    have hrx' := hray_asymp x rx hrx
    have hry' := hray_asymp y ry hry
    have hdist_xy : ∀ s t : NNReal,
        dist (rx s) (ry t) = Real.sqrt (((x 0 + (s : ℝ)) - (y 0 + (t : ℝ))) ^ 2 + (x 1 - y 1) ^ 2) := by
      intro s t
      have hc0 : ∀ (v : E2) (r : ℝ), (v + r • e₀).ofLp 0 = v.ofLp 0 + r := fun v r => by
        change v.ofLp 0 + r * (e₀.ofLp 0) = v.ofLp 0 + r; simp [e₀]
      have hc1 : ∀ (v : E2) (r : ℝ), (v + r • e₀).ofLp 1 = v.ofLp 1 := fun v r => by
        change v.ofLp 1 + r * (e₀.ofLp 1) = v.ofLp 1; simp [e₀]
      rw [hrx' s, hry' t, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs, hc0, hc1]
    have hge : ∀ s t : NNReal, dist (π x) (π y) ≤ dist (rx s) (ry t) := by
      intro s t
      rw [hdist_xy s t, Real.dist_eq]
      dsimp only [π]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hle : ∃ s t : NNReal, dist (rx s) (ry t) = dist (π x) (π y) := by
      refine ⟨Real.toNNReal (max 0 (y 0 - x 0)), Real.toNNReal (max 0 (x 0 - y 0)), ?_⟩
      rw [hdist_xy, Real.dist_eq]
      dsimp only [π]
      have h0 : (x 0 + (Real.toNNReal (max 0 (y 0 - x 0)) : ℝ)) -
          (y 0 + (Real.toNNReal (max 0 (x 0 - y 0)) : ℝ)) = 0 := by
        rw [Real.coe_toNNReal _ (le_max_left _ _), Real.coe_toNNReal _ (le_max_left _ _)]
        rcases le_total (x 0) (y 0) with h | h
        · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
      rw [h0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    have hbdd_outer : BddBelow (Set.range fun s : NNReal => ⨅ t : NNReal, dist (rx s) (ry t)) :=
      ⟨dist (π x) (π y), by
        rintro _ ⟨s, rfl⟩
        exact le_ciInf (hge s)⟩
    have hbdd_inner : ∀ s : NNReal, BddBelow (Set.range fun t : NNReal => dist (rx s) (ry t)) :=
      fun s => ⟨dist (π x) (π y), by rintro _ ⟨t, rfl⟩; exact hge s t⟩
    apply le_antisymm
    · exact le_ciInf fun s => le_ciInf fun t => hge s t
    · rcases hle with ⟨s₀, t₀, heq⟩
      calc ⨅ s : NNReal, ⨅ t : NNReal, dist (rx s) (ry t)
          ≤ ⨅ t : NNReal, dist (rx s₀) (ry t) := ciInf_le hbdd_outer s₀
        _ ≤ dist (rx s₀) (ry t₀) := ciInf_le (hbdd_inner s₀) t₀
        _ = dist (π x) (π y) := heq
  · intro h x
    have hh : h.1 = IsometryEquiv.refl E2 := h.2
    change π (h.1 x) = π x
    rw [hh]
    rfl

end WeakTitsCAT0.Stage2NonVacuity
