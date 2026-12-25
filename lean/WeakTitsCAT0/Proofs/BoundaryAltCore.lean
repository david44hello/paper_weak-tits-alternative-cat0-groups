-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Order.Zorn
public import Mathlib.Topology.Connected.Clopen
public import WeakTitsCAT0.Stage2Defs
public import WeakTitsCAT0.Proofs.VisualBoundary
public import WeakTitsCAT0.Proofs.ParallelHalfPlane

/-!
# Section 2: The Boundary Alternative Without Discreteness (Theorem 1.4)

Formalizes:
- Lemma 2.1 (`lemma_2_1_dual_symm`, `lemma_2_1_dual_inv`, `lemma_2_1_dual_nonempty`,
  `lemma_2_1_dual_closed`, `lemma_2_1_pi_convergence`, `lemma_2_1_radius`): duality
  properties, full `π`-convergence `∠_T(ξ, p) + ∠_T(η, q) ≤ π`, and radius inequality
  (helper lemmas are decomposed cleanly by role rather than matching the paper's sub-item numbering).
- Lemma 2.2 (`lemma_2_2_closing`): Ballmann's closing lemma for `G`-dual rank-one line endpoints.
- Lemma 2.3 (`lemma_2_3_countable_dense`, `lemma_2_3_minimal_subset`,
  `lemma_2_3_irreducible_of_no_join`): reduction to `(R0)–(R3)` (countable approximating subgroup,
  minimal `X'`, non-join, irreducible, boundary-minimal).
- Proposition 2.4 (`proposition_2_4_diam_and_connected` and corollary `proposition_2_4_connected`):
  Tits diameter `≤ 3π/2` (`TitsDiameterLeThreePiHalves`) and connectedness of `∂X`.
- Theorem 1.4 (`theorem_1_4_proof`): assembly of the boundary alternative from Section 2.1–2.3
  and `CLS26NonDiscreteCore`.
-/

@[expose] public section

namespace WeakTitsCAT0.Stage2

open Filter Topology WeakTitsCAT0.Boundary

universe u

/-! ### Section 2.1: Preliminary Boundary Helpers, Dual Points, and Full `π`-Convergence -/

section Helpers

variable {X : Type u} [MetricSpace X]

lemma titsAngle_eq_zero_iff {o : X} (ξ η : GeodesicRay o) :
    titsAngle ξ η = 0 ↔ ξ = η := by
  constructor
  · intro h
    have hsin := sin_half_titsAngle ξ η
    rw [h, zero_div, Real.sin_zero] at hsin
    ext t
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from t.coe_nonneg) with ht0 | htpos
    · have ht' : t = 0 := by ext; exact ht0.symm
      rw [ht', ξ.map_zero', η.map_zero']
    · let tPos : Set.Ioi (0 : ℝ) := ⟨(t : ℝ), htpos⟩
      have hle := (le_ciSup (titsAngle_ratio_bddAbove ξ η) tPos).trans_eq hsin.symm
      have hnn := titsAngle_ratio_nonneg ξ η tPos
      have h0 : dist (ξ t) (η t) / (2 * (t : ℝ)) = 0 := le_antisymm hle hnn
      have h2t : (2 * (t : ℝ)) ≠ 0 := by linarith
      have hd0 : dist (ξ t) (η t) = 0 := by
        rcases div_eq_zero_iff.mp h0 with hd | hfalse
        · exact hd
        · exact absurd hfalse h2t
      exact dist_eq_zero.mp hd0
  · rintro rfl
    exact titsAngle_self ξ

lemma rayProj_dist_ray_le (hcat : IsCAT0 X) {o : X} (x : X) (ξ : GeodesicRay o) {r K : NNReal}
    (hrK : (r : ℝ) ≤ K) (hKx : (K : ℝ) ≤ dist o x) (hKpos : 0 < (K : ℝ)) :
    dist (rayProj hcat o x r) (ξ r) ≤ ((r : ℝ) / K) * dist (rayProj hcat o x K) (ξ K) := by
  have hx_pos : 0 < dist o x := lt_of_lt_of_le hKpos hKx
  have hsegx := seg_subsegment (geoSeg_spec hcat o x) (div_nonneg hKpos.le hx_pos.le)
    ((div_le_one hx_pos).mpr hKx)
  have hsegξ := seg_of_ray ξ K
  have ht : (r : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg r.coe_nonneg hKpos.le, (div_le_one hKpos).mpr hrK⟩
  have hle := cat0_dist_le_mul hcat hsegx hsegξ ht
  have hminK : min 1 ((K : ℝ) / dist o x) = (K : ℝ) / dist o x :=
    min_eq_right ((div_le_one hx_pos).mpr hKx)
  have hminr : min 1 ((r : ℝ) / dist o x) = (r : ℝ) / dist o x :=
    min_eq_right ((div_le_one hx_pos).mpr (hrK.trans hKx))
  have hmul : ((r : ℝ) / K) * ((K : ℝ) / dist o x) = (r : ℝ) / dist o x := by
    field_simp [hKpos.ne']
  have hsub : ((r : ℝ) / K * K).toNNReal = r := by
    rw [div_mul_cancel₀ _ hKpos.ne', Real.toNNReal_coe]
  simpa [rayProj, hminK, hminr, hmul, hsub] using hle

lemma tendstoRay_comp (hcat : IsCAT0 X) {o : X} {x : ℕ → X} {ξ : GeodesicRay o}
    (hx : TendstoRay o x ξ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoRay o (x ∘ φ) ξ := by
  rw [tendstoRay_iff_rayProj hcat] at hx ⊢
  exact ⟨hx.1.comp hφ, fun r => (hx.2 r).comp hφ⟩

lemma tendstoRay_of_bdd_dist_ray (hcat : IsCAT0 X) {o : X} {x : ℕ → X} (ξ : GeodesicRay o)
    {C : ℝ} (hC : ∀ n : ℕ, dist (x n) (ξ (n : NNReal)) ≤ C) :
    TendstoRay o x ξ := by
  rw [tendstoRay_iff_rayProj hcat]
  let C' : ℝ := max C 0
  have hC' : ∀ n : ℕ, dist (x n) (ξ (n : NNReal)) ≤ C' :=
    fun n => (hC n).trans (le_max_left _ _)
  have hinf : Tendsto (fun n : ℕ => dist o (x n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + C')
    refine ⟨N, fun n hn => ?_⟩
    have htri := dist_triangle o (x n) (ξ (n : NNReal))
    have hξn : dist o (ξ (n : NNReal)) = (n : ℝ) := by simpa using ray_dist_zero ξ (n : NNReal)
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith [hC' n]
  refine ⟨hinf, fun r => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((r : ℝ) + C' + 1) (2 * (r : ℝ) * C' / ε + 1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hr_lt_n : (r : ℝ) + C' + 1 < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (hN.trans_le hnN)
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hr_lt_n
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by linarith
  let d := dist o (x n)
  have hξn : dist o (ξ (n : NNReal)) = (n : ℝ) := by simpa using ray_dist_zero ξ (n : NNReal)
  have hdiff : |d - (n : ℝ)| ≤ C' := by
    have h1 : d ≤ (n : ℝ) + C' := by
      have htri := dist_triangle o (ξ (n : NNReal)) (x n)
      rw [hξn, dist_comm (ξ (n : NNReal)) (x n)] at htri
      linarith [hC' n]
    have h2 : (n : ℝ) ≤ d + C' := by
      have htri := dist_triangle o (x n) (ξ (n : NNReal))
      rw [hξn] at htri
      linarith [hC' n]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hd_ge : (r : ℝ) + 1 ≤ d := by
    have := (abs_sub_le_iff.mp hdiff).2
    linarith
  have hd_pos : 0 < d := lt_of_lt_of_le (by linarith [r.coe_nonneg]) hd_ge
  have hr_le_d : (r : ℝ) ≤ d := by linarith
  have hmin : min 1 ((r : ℝ) / d) = (r : ℝ) / d := min_eq_right ((div_le_one hd_pos).mpr hr_le_d)
  have h1 : dist (geoSeg hcat o (x n) ((r : ℝ) / (n : ℝ))) (ξ r) ≤ ((r : ℝ) / (n : ℝ)) * C' := by
    have hle := cat0_dist_le_mul hcat (geoSeg_spec hcat o (x n)) (seg_of_ray ξ (n : NNReal))
      ⟨div_nonneg r.coe_nonneg hnpos.le, (div_le_one hnpos).mpr hr_le_n⟩
    have hsub : Real.toNNReal ((r : ℝ) / (n : ℝ) * ((n : NNReal) : ℝ)) = r := by
      simp [div_mul_cancel₀ _ hnpos.ne']
    rw [hsub] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hC' n) (div_nonneg r.coe_nonneg hnpos.le))
  have h2 : dist (rayProj hcat o (x n) r) (geoSeg hcat o (x n) ((r : ℝ) / (n : ℝ))) ≤
      ((r : ℝ) / (n : ℝ)) * C' := by
    rw [rayProj, hmin, (geoSeg_spec hcat o (x n)).2.2 _
      ⟨div_nonneg r.coe_nonneg hd_pos.le, (div_le_one hd_pos).mpr hr_le_d⟩ _
      ⟨div_nonneg r.coe_nonneg hnpos.le, (div_le_one hnpos).mpr hr_le_n⟩]
    have halg : |(r : ℝ) / d - (r : ℝ) / (n : ℝ)| * d = ((r : ℝ) / (n : ℝ)) * |d - (n : ℝ)| := by
      have heq : (r : ℝ) / d - (r : ℝ) / (n : ℝ) = -(((r : ℝ) / (n : ℝ)) * (d - (n : ℝ)) / d) := by
        field_simp [hd_pos.ne', hnpos.ne']; ring
      rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg (div_nonneg r.coe_nonneg hnpos.le),
        abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne']
    rw [halg]
    exact mul_le_mul_of_nonneg_left hdiff (div_nonneg r.coe_nonneg hnpos.le)
  have hlt : 2 * (((r : ℝ) / (n : ℝ)) * C') < ε := by
    have hgt : 2 * (r : ℝ) * C' / ε < (n : ℝ) :=
      lt_of_lt_of_le (by linarith [le_max_right ((r : ℝ) + C' + 1) (2 * (r : ℝ) * C' / ε + 1)])
        (hN.le.trans hnN)
    have hmul := (div_lt_iff₀ hε).mp hgt
    have heq : 2 * (((r : ℝ) / (n : ℝ)) * C') * (n : ℝ) = 2 * (r : ℝ) * C' := by
      field_simp [hnpos.ne']
    exact lt_of_mul_lt_mul_right (by rw [heq]; linarith) hnpos.le
  exact (dist_triangle _ _ _).trans_lt ((add_le_add h2 h1).trans_lt (by linarith))

/-- Given any geodesic ray `ξ` from `o₁`, there exists a geodesic ray `η` from `o` staying
within distance `dist o o₁` of `ξ`. -/
lemma exists_asymptotic_ray_basepoint (hcat : IsCAT0 X) [ProperSpace X] (o o₁ : X)
    (ξ : GeodesicRay o₁) :
    ∃ η : GeodesicRay o, ∀ t : NNReal, dist (η t) (ξ t) ≤ dist o o₁ := by
  have hinf : Tendsto (fun n : ℕ => dist o (ξ n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + dist o o₁)
    refine ⟨N, fun n hn => ?_⟩
    have hfn : dist o₁ (ξ n) = (n : ℝ) := by simpa using ray_dist_zero ξ n
    have htri := dist_triangle o₁ o (ξ n)
    rw [dist_comm o₁ o] at htri
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  obtain ⟨φ, η, hφ, hlim⟩ := exists_tendstoRay_subseq hcat hinf
  refine ⟨η, fun t => ?_⟩
  have hlim_t := ((tendstoRay_iff_rayProj hcat).mp hlim).2 t
  have hdist_lim : Tendsto (fun n => dist (rayProj hcat o (ξ (φ n)) t) (ξ t))
      atTop (nhds (dist (η t) (ξ t))) := hlim_t.dist tendsto_const_nhds
  have h_rhs_lim : Tendsto (fun n : ℕ => dist o o₁ + ((t : ℝ) / (φ n : ℝ)) * dist o o₁)
      atTop (nhds (dist o o₁)) := by
    have hdiv : Tendsto (fun n : ℕ => ((t : ℝ) / (φ n : ℝ)) * dist o o₁) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (t : ℝ) / (φ n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      simpa using h1.mul tendsto_const_nhds
    simpa using tendsto_const_nhds.add hdiv
  refine le_of_tendsto_of_tendsto hdist_lim h_rhs_lim ?_
  filter_upwards [(tendsto_atTop.mp hφ.tendsto_atTop) (Nat.ceil (t : ℝ) + 1),
    (tendsto_atTop.mp ((tendstoRay_iff_rayProj hcat).mp hlim).1) ((t : ℝ) + 1)] with n hn_φ hn_d
  have ht_le : (t : ℝ) ≤ (φ n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn_φ)
  have hφ_pos : (0 : ℝ) < (φ n : ℝ) := by
    have : 1 ≤ φ n := le_trans (Nat.le_add_left 1 _) hn_φ
    exact_mod_cast this
  let m : NNReal := (φ n : NNReal)
  let d_n : ℝ := dist o (ξ m)
  have hn_d' : (t : ℝ) + 1 ≤ d_n := hn_d
  have hdn_pos : 0 < d_n := lt_of_lt_of_le (by linarith [t.coe_nonneg]) hn_d'
  have ht_dn : (t : ℝ) ≤ d_n := by linarith
  have hseg1 := geoSeg_spec hcat o (ξ m)
  have hseg2 := seg_of_ray ξ m
  have hm_pos : (0 : ℝ) < (m : ℝ) := hφ_pos
  have hu : (t : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.coe_nonneg hm_pos.le, (div_le_one hm_pos).mpr ht_le⟩
  have hconv := cat0_dist_convex hcat hseg1 hseg2 hu
  have hζu : Real.toNNReal ((t : ℝ) / (m : ℝ) * (m : ℝ)) = t := by
    rw [div_mul_cancel₀ _ hm_pos.ne', Real.toNNReal_coe]
  rw [dist_self, mul_zero, add_zero, hζu] at hconv
  have hconv' : dist (geoSeg hcat o (ξ m) ((t : ℝ) / m)) (ξ t) ≤ dist o o₁ :=
    hconv.trans (by nlinarith [hu.1, dist_nonneg (x := o) (y := o₁)])
  have hmin : min 1 ((t : ℝ) / d_n) = (t : ℝ) / d_n := min_eq_right ((div_le_one hdn_pos).mpr ht_dn)
  have hseg_diff : dist (rayProj hcat o (ξ m) t) (geoSeg hcat o (ξ m) ((t : ℝ) / m)) ≤
      ((t : ℝ) / m) * dist o o₁ := by
    rw [rayProj, hmin, hseg1.2.2 _ ⟨div_nonneg t.coe_nonneg hdn_pos.le, (div_le_one hdn_pos).mpr ht_dn⟩
      _ hu]
    have hdm : |d_n - (m : ℝ)| ≤ dist o o₁ := by
      have hfm : dist o₁ (ξ m) = (m : ℝ) := ray_dist_zero ξ m
      have h1 : d_n ≤ dist o o₁ + (m : ℝ) := by
        simpa [d_n, hfm] using dist_triangle o o₁ (ξ m)
      have h2 : (m : ℝ) ≤ dist o o₁ + d_n := by
        have := dist_triangle o₁ o (ξ m)
        rw [dist_comm o₁ o, hfm] at this
        exact this
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have halg : |(t : ℝ) / d_n - (t : ℝ) / (m : ℝ)| * d_n = ((t : ℝ) / (m : ℝ)) * |d_n - (m : ℝ)| := by
      have heq : (t : ℝ) / d_n - (t : ℝ) / (m : ℝ) = -(((t : ℝ) / (m : ℝ)) * (d_n - (m : ℝ)) / d_n) := by
        field_simp [hdn_pos.ne', hm_pos.ne']; ring
      rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg (div_nonneg t.coe_nonneg hm_pos.le),
        abs_of_pos hdn_pos, div_mul_cancel₀ _ hdn_pos.ne']
    rw [halg]
    exact mul_le_mul_of_nonneg_left hdm (div_nonneg t.coe_nonneg hm_pos.le)
  calc dist (rayProj hcat o (ξ (φ n)) t) (ξ t)
      ≤ dist (rayProj hcat o (ξ m) t) (geoSeg hcat o (ξ m) ((t : ℝ) / m)) +
          dist (geoSeg hcat o (ξ m) ((t : ℝ) / m)) (ξ t) := dist_triangle _ _ _
    _ ≤ ((t : ℝ) / m) * dist o o₁ + dist o o₁ := add_le_add hseg_diff hconv'
    _ = dist o o₁ + ((t : ℝ) / (φ n : ℝ)) * dist o o₁ := by simp [m]; ring

/-- Two pairs of rays in CAT(0) spaces whose images under an isometry stay at bounded distance
from another pair of rays have equal `titsAngle`. -/
lemma titsAngle_eq_of_bdd_dist {Y : Type u} [MetricSpace Y] (hcatX : IsCAT0 X) (hcatY : IsCAT0 Y)
    {o : X} {o' : Y} (f : Y → X) (hf : Isometry f)
    {η₁ η₂ : GeodesicRay o'} {ξ₁ ξ₂ : GeodesicRay o}
    (hb₁ : ∃ C : ℝ, ∀ t : NNReal, dist (f (η₁ t)) (ξ₁ t) ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ t : NNReal, dist (f (η₂ t)) (ξ₂ t) ≤ C) :
    titsAngle ξ₁ ξ₂ = titsAngle η₁ η₂ := by
  rcases hb₁ with ⟨C₁, hC₁⟩
  rcases hb₂ with ⟨C₂, hC₂⟩
  let C : ℝ := max 0 (C₁ + C₂)
  have hdiff1 : ∀ t : NNReal, dist (ξ₁ t) (ξ₂ t) ≤ dist (η₁ t) (η₂ t) + C := by
    intro t
    have hiso : dist (f (η₁ t)) (f (η₂ t)) = dist (η₁ t) (η₂ t) := hf.dist_eq _ _
    have ht := dist_triangle4 (ξ₁ t) (f (η₁ t)) (f (η₂ t)) (ξ₂ t)
    rw [dist_comm (ξ₁ t) (f (η₁ t)), hiso] at ht
    linarith [hC₁ t, hC₂ t, le_max_right 0 (C₁ + C₂)]
  have hdiff2 : ∀ t : NNReal, dist (η₁ t) (η₂ t) ≤ dist (ξ₁ t) (ξ₂ t) + C := by
    intro t
    have hiso : dist (f (η₁ t)) (f (η₂ t)) = dist (η₁ t) (η₂ t) := hf.dist_eq _ _
    have ht := dist_triangle4 (f (η₁ t)) (ξ₁ t) (ξ₂ t) (f (η₂ t))
    rw [hiso, dist_comm (ξ₂ t) (f (η₂ t))] at ht
    linarith [hC₁ t, hC₂ t, le_max_right 0 (C₁ + C₂)]
  have hsup_le : ∀ {A B : Type u} [MetricSpace A] [MetricSpace B] (hA : IsCAT0 A)
      {oA : A} {oB : B} (u₁ u₂ : GeodesicRay oA) (v₁ v₂ : GeodesicRay oB),
      (∀ t : NNReal, dist (u₁ t) (u₂ t) ≤ dist (v₁ t) (v₂ t) + C) →
      (⨆ t : Set.Ioi (0 : ℝ), dist (u₁ ⟨t.1, t.2.le⟩) (u₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤
        (⨆ t : Set.Ioi (0 : ℝ), dist (v₁ ⟨t.1, t.2.le⟩) (v₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    intro A B _ _ hA oA oB u₁ u₂ v₁ v₂ hle_d
    let S := ⨆ t : Set.Ioi (0 : ℝ), dist (v₁ ⟨t.1, t.2.le⟩) (v₂ ⟨t.1, t.2.le⟩) / (2 * t.1)
    refine ciSup_le fun t => le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max t.1 (C / (2 * ε)))
    have htpos : 0 < t.1 := t.2
    have hMpos : (0 : ℝ) < (M : ℝ) :=
      lt_of_lt_of_le htpos (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM))
    have htM : t.1 ≤ (M : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM)
    have hmono := titsAngle_ratio_mono hA u₁ u₂ (s := t) (t := ⟨(M : ℝ), hMpos⟩) htM
    let M' : NNReal := ⟨(M : ℝ), hMpos.le⟩
    have hleS : dist (v₁ M') (v₂ M') / (2 * (M : ℝ)) ≤ S :=
      le_ciSup (titsAngle_ratio_bddAbove v₁ v₂) ⟨(M : ℝ), hMpos⟩
    have hCε : C / (2 * (M : ℝ)) ≤ ε := by
      have h1 : C / (2 * ε) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (M : ℝ))]
      have h2 := (div_lt_iff₀ (by linarith : 0 < 2 * ε)).mp h1
      linarith
    have hsplit : (dist (v₁ M') (v₂ M') + C) / (2 * (M : ℝ)) =
        dist (v₁ M') (v₂ M') / (2 * (M : ℝ)) + C / (2 * (M : ℝ)) := by
      field_simp [hMpos.ne']
    exact hmono.trans ((div_le_div_of_nonneg_right (hle_d M') (by linarith)).trans (by linarith))
  have heq : (⨆ t : Set.Ioi (0 : ℝ), dist (ξ₁ ⟨t.1, t.2.le⟩) (ξ₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) =
      (⨆ t : Set.Ioi (0 : ℝ), dist (η₁ ⟨t.1, t.2.le⟩) (η₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) :=
    le_antisymm (hsup_le hcatX ξ₁ ξ₂ η₁ η₂ hdiff1) (hsup_le hcatY η₁ η₂ ξ₁ ξ₂ hdiff2)
  unfold titsAngle
  rw [heq]

end Helpers

section Lemma21

variable {G X : Type u} [Group G] [MetricSpace X] [MulAction G X]

lemma isBoundaryInvariant_iff_boundaryAct (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X) (M : Set (GeodesicRay o)) :
    IsBoundaryInvariant G o M ↔
      ∀ g : G, ∀ ξ ∈ M, boundaryAct hcat hiso o g ξ ∈ M := by
  constructor
  · intro hinv g ξ hξ
    refine hinv g ξ hξ (boundaryAct hcat hiso o g ξ) ⟨dist o (g • o), fun t => ?_⟩
    rw [dist_comm]
    exact dist_boundaryAct_le hcat hiso o g ξ t
  · intro hact g ξ hξ η ⟨C, hC⟩
    have hEq : η = boundaryAct hcat hiso o g ξ :=
      boundaryAct_unique hcat hiso o g ξ η ⟨C, fun t => by rw [dist_comm]; exact hC t⟩
    rw [hEq]
    exact hact g ξ hξ

/-- Lemma 2.1(1): Duality `IsGDual` is symmetric. -/
lemma lemma_2_1_dual_symm {o : X} {ξ η : GeodesicRay o}
    (h : IsGDual G o ξ η) : IsGDual G o η ξ := by
  rcases h with ⟨g, h1, h2⟩
  exact ⟨fun n => (g n)⁻¹, by simpa using h2, h1⟩

/-- Lemma 2.1(2): `GDualSet G o ξ` is `G`-invariant. -/
lemma lemma_2_1_dual_inv (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X) (ξ : GeodesicRay o) :
    IsBoundaryInvariant G o (GDualSet G o ξ) := by
  rw [isBoundaryInvariant_iff_boundaryAct hcat hiso o]
  intro h η ⟨g, hg1, hg2⟩
  refine ⟨fun n => h * g n, ?_, tendstoRay_smul_left hcat hiso hg2 h⟩
  have h1 := tendstoRay_smul_right hcat hiso hg1 h⁻¹
  simpa [mul_inv_rev] using h1

/-- Lemma 2.1(3): When `G` acts cocompactly by isometries on a proper CAT(0) space `X`,
`GDualSet G o ξ` is nonempty for every `ξ ∈ ∂X`. -/
lemma lemma_2_1_dual_nonempty (hcat : IsCAT0 X) [ProperSpace X]
    (hcoc : IsCocompactAction G X) (o : X) (ξ : GeodesicRay o) :
    (GDualSet G o ξ).Nonempty := by
  rcases hcoc with ⟨hiso, K, hK_comp, hK_cov⟩
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall o
  have hcov_n : ∀ n : ℕ, ∃ h : G, ∃ k ∈ K, h • k = ξ (n : NNReal) :=
    fun n => hK_cov (ξ (n : NNReal))
  choose h k hk_mem hk_eq using hcov_n
  let g : ℕ → G := fun n => (h n)⁻¹
  have hdist_ξ : ∀ n : ℕ, dist ((g n)⁻¹ • o) (ξ (n : NNReal)) ≤ R := by
    intro n
    have heq : (g n)⁻¹ = h n := inv_inv (h n)
    rw [heq, ← hk_eq n, (hiso (h n)).dist_eq, dist_comm]
    exact Metric.mem_closedBall.mp (hR (hk_mem n))
  have hginv : TendstoRay o (fun n => (g n)⁻¹ • o) ξ :=
    tendstoRay_of_bdd_dist_ray hcat ξ hdist_ξ
  have hinf : Tendsto (fun n => dist o (g n • o)) atTop atTop := by
    have heq : (fun n => dist o (g n • o)) = (fun n => dist o ((g n)⁻¹ • o)) := by
      ext n
      have h1 := (hiso (g n)⁻¹).dist_eq o (g n • o)
      rw [inv_smul_smul, dist_comm] at h1
      exact h1.symm
    rw [heq]
    exact hginv.1
  obtain ⟨φ, η, hφ, hη⟩ := exists_tendstoRay_subseq hcat hinf
  exact ⟨η, g ∘ φ, tendstoRay_comp hcat hginv hφ.tendsto_atTop, hη⟩

/-- Lemma 2.1(4): `GDualSet G o ξ` is closed in `∂X`. -/
lemma lemma_2_1_dual_closed (hcat : IsCAT0 X) [ProperSpace X]
    (o : X) (ξ : GeodesicRay o) :
    IsClosed (GDualSet G o ξ) := by
  have : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  refine IsSeqClosed.isClosed fun η_seq η hmem hlim => ?_
  have hex : ∀ m : ℕ, ∃ g : G,
      ((m : ℝ) + 1 ≤ dist o (g⁻¹ • o)) ∧
      ((m : ℝ) + 1 ≤ dist o (g • o)) ∧
      dist (rayProj hcat o (g⁻¹ • o) (m : NNReal)) (ξ (m : NNReal)) < 1 / ((m : ℝ) + 1) ∧
      dist (rayProj hcat o (g • o) (m : NNReal)) (η (m : NNReal)) < 2 / ((m : ℝ) + 1) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hη_m := Metric.tendsto_nhds.mp ((ray_tendsto_iff_pointwise.mp hlim) (m : NNReal))
      (1 / ((m : ℝ) + 1)) hpos
    obtain ⟨k, hk⟩ := hη_m.exists
    rcases hmem k with ⟨g_seq, hg1, hg2⟩
    rw [tendstoRay_iff_rayProj hcat] at hg1 hg2
    have hev1 := hg1.1.eventually (eventually_ge_atTop ((m : ℝ) + 1))
    have hev2 := hg2.1.eventually (eventually_ge_atTop ((m : ℝ) + 1))
    have hev3 := Metric.tendsto_nhds.mp (hg1.2 (m : NNReal)) (1 / ((m : ℝ) + 1)) hpos
    have hev4 := Metric.tendsto_nhds.mp (hg2.2 (m : NNReal)) (1 / ((m : ℝ) + 1)) hpos
    obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
    refine ⟨g_seq n, hn1, hn2, hn3, ?_⟩
    calc dist (rayProj hcat o (g_seq n • o) (m : NNReal)) (η (m : NNReal))
        ≤ dist (rayProj hcat o (g_seq n • o) (m : NNReal)) (η_seq k (m : NNReal)) +
            dist (η_seq k (m : NNReal)) (η (m : NNReal)) := dist_triangle _ _ _
      _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add hn4 hk
      _ = 2 / ((m : ℝ) + 1) := by ring
  choose g hg1 hg2 hg3 hg4 using hex
  have hconv : ∀ (x : ℕ → X) (ζ : GeodesicRay o) (C : ℝ),
      (∀ m : ℕ, (m : ℝ) + 1 ≤ dist o (x m)) →
      (∀ m : ℕ, dist (rayProj hcat o (x m) (m : NNReal)) (ζ (m : NNReal)) < C / ((m : ℝ) + 1)) →
      TendstoRay o x ζ := by
    intro x ζ C hd hproj
    rw [tendstoRay_iff_rayProj hcat]
    have hinf : Tendsto (fun m : ℕ => dist o (x m)) atTop atTop :=
      tendsto_atTop_mono (fun m => (le_add_of_nonneg_right zero_le_one).trans (hd m))
        tendsto_natCast_atTop_atTop
    refine ⟨hinf, fun r => ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (max ((r : ℝ) + 1) (C / ε))
    filter_upwards [eventually_ge_atTop M] with m hm
    have hmM : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hrm : (r : ℝ) ≤ (m : ℝ) := by linarith [le_max_left ((r : ℝ) + 1) (C / ε)]
    have hmpos : (0 : ℝ) < (m : ℝ) :=
      lt_of_lt_of_le (by linarith [r.coe_nonneg])
        ((le_trans (le_max_left _ _) hM.le).trans hmM)
    have hmd : (m : ℝ) ≤ dist o (x m) := by linarith [hd m]
    have hle := rayProj_dist_ray_le hcat (x m) ζ (r := r) (K := (m : NNReal)) hrm hmd hmpos
    have hfrac : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr hrm
    have hlt_ε : C / ((m : ℝ) + 1) < ε := by
      have hgt : C / ε < (m : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) (hM.trans_le hmM)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    calc dist (rayProj hcat o (x m) r) (ζ r)
        ≤ ((r : ℝ) / (m : ℝ)) * dist (rayProj hcat o (x m) (m : NNReal)) (ζ (m : NNReal)) := hle
      _ ≤ 1 * dist (rayProj hcat o (x m) (m : NNReal)) (ζ (m : NNReal)) :=
          mul_le_mul_of_nonneg_right hfrac dist_nonneg
      _ = dist (rayProj hcat o (x m) (m : NNReal)) (ζ (m : NNReal)) := one_mul _
      _ < C / ((m : ℝ) + 1) := hproj m
      _ < ε := hlt_ε
  exact ⟨g,
    hconv (fun m => (g m)⁻¹ • o) ξ 1 hg1 hg3,
    hconv (fun m => g m • o) η 2 hg2 hg4⟩

/-- Lemma 2.1(5) (Full `π`-convergence): If `(g_n)⁻¹ • o → ξ`, `g_n • o → η`, and
`boundaryAct (g_n) p → q`, then `∠_T(ξ, p) + ∠_T(η, q) ≤ π`. -/
theorem lemma_2_1_pi_convergence (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) {o : X}
    {g : ℕ → G} {ξ η p q : GeodesicRay o}
    (hginv : TendstoRay o (fun n => (g n)⁻¹ • o) ξ)
    (hg : TendstoRay o (fun n => g n • o) η)
    (hpq : Tendsto (fun n => boundaryAct hcat hiso o (g n) p) atTop (nhds q)) :
    titsAngle ξ p + titsAngle η q ≤ Real.pi := by
  rw [tendstoRay_iff_rayProj hcat] at hginv hg
  have hsq_sum : ∀ (s R : Set.Ioi (0 : ℝ)),
      (dist (ξ ⟨s.1, s.2.le⟩) (p ⟨s.1, s.2.le⟩) / (2 * s.1)) ^ 2 +
      (dist (η ⟨R.1, R.2.le⟩) (q ⟨R.1, R.2.le⟩) / (2 * R.1)) ^ 2 ≤ 1 := by
    intro s R
    have hspos : 0 < s.1 := s.2
    have hRpos : 0 < R.1 := R.2
    let s' : NNReal := ⟨s.1, hspos.le⟩
    let R' : NNReal := ⟨R.1, hRpos.le⟩
    let u : ℕ → ℝ := fun n => dist (rayProj hcat o ((g n)⁻¹ • o) s') (p s') / (2 * s.1)
    let w : ℕ → ℝ := fun n =>
      dist (rayProj hcat o (g n • o) R') (boundaryAct hcat hiso o (g n) p R') / (2 * R.1)
    have hu_lim : Tendsto u atTop (nhds (dist (ξ s') (p s') / (2 * s.1))) :=
      ((hginv.2 s').dist tendsto_const_nhds).div_const (2 * s.1)
    have hw_lim : Tendsto w atTop (nhds (dist (η R') (q R') / (2 * R.1))) :=
      ((hg.2 R').dist ((ray_tendsto_iff_pointwise.mp hpq) R')).div_const (2 * R.1)
    have hsum_lim : Tendsto (fun n => (u n) ^ 2 + (w n) ^ 2) atTop
        (nhds ((dist (ξ s') (p s') / (2 * s.1)) ^ 2 + (dist (η R') (q R') / (2 * R.1)) ^ 2)) :=
      (hu_lim.pow 2).add (hw_lim.pow 2)
    refine le_of_tendsto hsum_lim ?_
    filter_upwards [hginv.1.eventually (eventually_ge_atTop (max (s.1 + 1) (R.1 + 1)))] with n hn_a
    let x := (g n)⁻¹ • o
    let a := dist o x
    have ha_eq : dist o (g n • o) = a := by
      have h1 := (hiso (g n)).dist_eq ((g n)⁻¹ • o) o
      rw [smul_inv_smul, dist_comm ((g n)⁻¹ • o) o] at h1
      exact h1
    have ha_s : s.1 ≤ a := by linarith [le_max_left (s.1 + 1) (R.1 + 1)]
    have ha_R : R.1 ≤ a := by linarith [le_max_right (s.1 + 1) (R.1 + 1)]
    have ha_pos : 0 < a := lt_of_lt_of_le hRpos ha_R
    let b : ℕ → ℝ := fun r => dist x (p r)
    have hbr_bounds : ∀ r : ℕ, (r : ℝ) - a ≤ b r ∧ b r ≤ (r : ℝ) + a := fun r => by
      have hpr : dist o (p r) = (r : ℝ) := by simpa using ray_dist_zero p r
      have h1 : b r ≤ (r : ℝ) + a := by
        have := dist_triangle x o (p r)
        rw [dist_comm x o, hpr] at this; linarith
      have h2 : (r : ℝ) - a ≤ b r := by
        have := dist_triangle o x (p r)
        rw [hpr] at this; linarith
      exact ⟨h2, h1⟩
    have hb_div_r : Tendsto (fun r : ℕ => b r / (r : ℝ)) atTop (nhds 1) := by
      have hlo : Tendsto (fun r : ℕ => (1 : ℝ) - a / (r : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := a)).div_atTop tendsto_natCast_atTop_atTop)
      have hhi : Tendsto (fun r : ℕ => (1 : ℝ) + a / (r : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := a)).div_atTop tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with r hr
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have h1 : (1 : ℝ) - a / (r : ℝ) = ((r : ℝ) - a) / (r : ℝ) := by field_simp [hrpos.ne']
        rw [h1]; exact div_le_div_of_nonneg_right (hbr_bounds r).1 hrpos.le
      · filter_upwards [eventually_ge_atTop 1] with r hr
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have h1 : (1 : ℝ) + a / (r : ℝ) = ((r : ℝ) + a) / (r : ℝ) := by field_simp [hrpos.ne']
        rw [h1]; exact div_le_div_of_nonneg_right (hbr_bounds r).2 hrpos.le
    have hproj_lim : Tendsto (fun r : ℕ => rayProj hcat o (g n • p r) R')
        atTop (nhds (boundaryAct hcat hiso o (g n) p R')) := by
      rw [Metric.tendsto_nhds]
      intro τ hτ
      obtain ⟨M, hM⟩ := exists_nat_gt (max (R.1 + 2 * a + 1) (2 * R.1 * a / τ + 1))
      filter_upwards [eventually_ge_atTop M] with r hr
      have hrM : (M : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have hrpos : (0 : ℝ) < (r : ℝ) :=
        lt_of_lt_of_le (by linarith [hRpos, ha_pos]) ((le_trans (le_max_left _ _) hM.le).trans hrM)
      have hbr_eq : dist o (g n • p r) = b r := by
        have h1 := (hiso (g n)).dist_eq x (p r)
        rw [smul_inv_smul] at h1
        exact h1
      have hbr_ge : R.1 + a ≤ b r := by
        have := (hbr_bounds r).1
        linarith [le_trans (le_max_left _ _) hM.le]
      have hbr_pos : 0 < b r := by linarith [hRpos, ha_pos]
      have hR_le_r : R.1 ≤ (r : ℝ) := by linarith [le_trans (le_max_left _ _) hM.le, ha_pos]
      have hR_le_br : R.1 ≤ b r := by linarith [ha_pos]
      have hmin_br : min 1 ((R' : ℝ) / dist o (g n • p r)) = R.1 / b r := by
        change min 1 (R.1 / dist o (g n • p r)) = R.1 / b r
        rw [hbr_eq]; exact min_eq_right ((div_le_one hbr_pos).mpr hR_le_br)
      have h1 : dist (geoSeg hcat o (g n • p r) (R.1 / r))
          (boundaryAct hcat hiso o (g n) p R') ≤ (R.1 / r) * a := by
        have hle := cat0_dist_le_mul hcat (geoSeg_spec hcat o (g n • p r))
          (seg_of_ray (boundaryAct hcat hiso o (g n) p) (r : NNReal))
          ⟨div_nonneg hRpos.le hrpos.le, (div_le_one hrpos).mpr hR_le_r⟩
        have hsub : Real.toNNReal ((R.1 / (r : ℝ)) * ((r : NNReal) : ℝ)) = R' := by
          ext; simp [R', div_mul_cancel₀ _ hrpos.ne', hRpos.le]
          rfl
        rw [hsub, dist_comm (g n • p r)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left
          ((dist_boundaryAct_le hcat hiso o (g n) p r).trans_eq ha_eq)
          (div_nonneg hRpos.le hrpos.le))
      have h2 : dist (rayProj hcat o (g n • p r) R')
          (geoSeg hcat o (g n • p r) (R.1 / r)) ≤ (R.1 / r) * a := by
        rw [rayProj, hmin_br, (geoSeg_spec hcat o (g n • p r)).2.2 _
          ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hR_le_br⟩ _
          ⟨div_nonneg hRpos.le hrpos.le, (div_le_one hrpos).mpr hR_le_r⟩, hbr_eq]
        have hdiff_br : |(r : ℝ) - b r| ≤ a :=
          abs_sub_le_iff.mpr ⟨by linarith [(hbr_bounds r).1], by linarith [(hbr_bounds r).2]⟩
        have halg : |R.1 / b r - R.1 / r| * b r = (R.1 / r) * |(r : ℝ) - b r| := by
          have heq : R.1 / b r - R.1 / r = (R.1 / r) * ((r : ℝ) - b r) / b r := by
            field_simp [hbr_pos.ne', hrpos.ne']
          rw [heq, abs_div, abs_mul, abs_of_nonneg (div_nonneg hRpos.le hrpos.le),
            abs_of_pos hbr_pos, div_mul_cancel₀ _ hbr_pos.ne']
        rw [halg]
        exact mul_le_mul_of_nonneg_left hdiff_br (div_nonneg hRpos.le hrpos.le)
      have hlt : 2 * ((R.1 / r) * a) < τ := by
        have hgt : 2 * R.1 * a / τ < (r : ℝ) :=
          lt_of_lt_of_le (by linarith [le_max_right (R.1 + 2 * a + 1) (2 * R.1 * a / τ + 1)])
            (hM.le.trans hrM)
        have hmul := (div_lt_iff₀ hτ).mp hgt
        have hEq : 2 * ((R.1 / r) * a) * (r : ℝ) = 2 * R.1 * a := by field_simp [hrpos.ne']
        exact lt_of_mul_lt_mul_right (by rw [hEq]; linarith) hrpos.le
      exact (dist_triangle _ _ _).trans_lt ((add_le_add h2 h1).trans_lt (by linarith))
    let v : ℕ → ℝ := fun r =>
      dist (rayProj hcat o (g n • o) R') (rayProj hcat o (g n • p r) R') / (2 * R.1)
    have hv_lim : Tendsto v atTop (nhds (w n)) :=
      (tendsto_const_nhds.dist hproj_lim).div_const (2 * R.1)
    have hr_lim : Tendsto (fun r : ℕ => (u n) ^ 2 + (b r / (r : ℝ)) * (v r) ^ 2) atTop
        (nhds ((u n) ^ 2 + (w n) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hb_div_r.mul (hv_lim.pow 2))
    refine le_of_tendsto hr_lim ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max (s.1 + 1) (2 * a + R.1 + 1))
    filter_upwards [eventually_ge_atTop M] with r hr
    have hrM : (M : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    have hr_s : s.1 ≤ (r : ℝ) := by linarith [le_max_left (s.1 + 1) (2 * a + R.1 + 1), hM]
    have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hspos hr_s
    have hbr_ge : R.1 ≤ b r := by
      have := (hbr_bounds r).1
      linarith [le_max_right (s.1 + 1) (2 * a + R.1 + 1), ha_pos, hM]
    have hbr_pos : 0 < b r := lt_of_lt_of_le hRpos hbr_ge
    have hcat1 := hcat.2 o x (p r) (geoSeg hcat o x)
      (fun t => p (Real.toNNReal (t * ((r : NNReal) : ℝ))))
      (geoSeg_spec hcat o x) (seg_of_ray p (r : NNReal))
      (s.1 / a) ⟨div_nonneg hspos.le ha_pos.le, (div_le_one ha_pos).mpr ha_s⟩
      (s.1 / r) ⟨div_nonneg hspos.le hr_pos.le, (div_le_one hr_pos).mpr hr_s⟩
    have hmin_s : min 1 ((s' : ℝ) / a) = s.1 / a :=
      min_eq_right ((div_le_one ha_pos).mpr ha_s)
    have hsub_s : Real.toNNReal ((s.1 / (r : ℝ)) * ((r : NNReal) : ℝ)) = s' := by
      ext; simp [s', div_mul_cancel₀ _ hr_pos.ne', hspos.le]
      rfl
    have hpr_eq : dist o (p r) = (r : ℝ) := by simpa using ray_dist_zero p r
    rw [hsub_s, hpr_eq] at hcat1
    have hu_bound : (u n) ^ 2 ≤ ((b r) ^ 2 - (a - (r : ℝ)) ^ 2) / (4 * a * (r : ℝ)) := by
      have hproj_s : rayProj hcat o x s' = geoSeg hcat o x (s.1 / a) := by
        rw [rayProj, show dist o x = a from rfl, hmin_s]
      have hcat1_alg : ((s.1 / a) ^ 2 - (s.1 / a) * (s.1 / r)) * a ^ 2 +
          ((s.1 / r) ^ 2 - (s.1 / a) * (s.1 / r)) * (r : ℝ) ^ 2 +
          (s.1 / a) * (s.1 / r) * (b r) ^ 2 =
          (s.1 ^ 2 / (a * r)) * ((b r) ^ 2 - (a - r) ^ 2) := by
        field_simp [ha_pos.ne', hr_pos.ne']; ring
      have h1 : dist (rayProj hcat o x s') (p s') ^ 2 ≤
          (s.1 ^ 2 / (a * r)) * ((b r) ^ 2 - (a - r) ^ 2) := by
        rw [hproj_s]; exact hcat1.trans_eq hcat1_alg
      have h4s : 0 < (2 * s.1) ^ 2 := by positivity
      have h2 := div_le_div_of_nonneg_right h1 h4s.le
      have halg : (s.1 ^ 2 / (a * (r : ℝ))) * ((b r) ^ 2 - (a - (r : ℝ)) ^ 2) / (2 * s.1) ^ 2 =
          ((b r) ^ 2 - (a - (r : ℝ)) ^ 2) / (4 * a * (r : ℝ)) := by
        field_simp [hspos.ne', ha_pos.ne', hr_pos.ne']; ring
      simpa [u, div_pow, halg] using h2
    let α := fun t => geoSeg hcat o x (1 - t)
    have hα : IsGeodesicSegment x o α := seg_reverse (geoSeg_spec hcat o x)
    have hβ := geoSeg_spec hcat x (p r)
    have hcat2 := hcat.2 x o (p r) α (geoSeg hcat x (p r)) hα hβ
      (R.1 / a) ⟨div_nonneg hRpos.le ha_pos.le, (div_le_one ha_pos).mpr ha_R⟩
      (R.1 / b r) ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hbr_ge⟩
    rw [dist_comm x o, hpr_eq] at hcat2
    have hcat2_alg : ((R.1 / a) ^ 2 - (R.1 / a) * (R.1 / b r)) * a ^ 2 +
        ((R.1 / b r) ^ 2 - (R.1 / a) * (R.1 / b r)) * (b r) ^ 2 +
        (R.1 / a) * (R.1 / b r) * (r : ℝ) ^ 2 =
        (R.1 ^ 2 / (a * b r)) * ((a + (r : ℝ)) ^ 2 - (b r) ^ 2 + 2 * a * (b r - a - (r : ℝ))) := by
      field_simp [ha_pos.ne', hbr_pos.ne']; ring
    have htri_neg : 2 * a * (b r - a - (r : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by linarith [(hbr_bounds r).2]))
    have hα_gn : g n • α (R.1 / a) = rayProj hcat o (g n • o) R' := by
      have hseg_g : IsGeodesicSegment o (g n • o) (fun t => g n • α t) := by
        simpa [x, smul_inv_smul] using seg_comp_isometry (hiso (g n)) hα
      have hmin : min 1 ((R' : ℝ) / dist o (g n • o)) = R.1 / a := by
        rw [ha_eq]; exact min_eq_right ((div_le_one ha_pos).mpr ha_R)
      rw [rayProj, hmin]
      exact seg_unique hcat hseg_g (geoSeg_spec hcat o (g n • o))
        ⟨div_nonneg hRpos.le ha_pos.le, (div_le_one ha_pos).mpr ha_R⟩
    have hβ_gn : g n • geoSeg hcat x (p r) (R.1 / b r) = rayProj hcat o (g n • p r) R' := by
      have hseg_g : IsGeodesicSegment o (g n • p r) (fun t => g n • geoSeg hcat x (p r) t) := by
        simpa [x, smul_inv_smul] using seg_comp_isometry (hiso (g n)) hβ
      have hbr_eq : dist o (g n • p r) = b r := by
        have h1 := (hiso (g n)).dist_eq x (p r)
        rw [smul_inv_smul] at h1
        exact h1
      have hmin : min 1 ((R' : ℝ) / dist o (g n • p r)) = R.1 / b r := by
        rw [hbr_eq]; exact min_eq_right ((div_le_one hbr_pos).mpr hbr_ge)
      rw [rayProj, hmin]
      exact seg_unique hcat hseg_g (geoSeg_spec hcat o (g n • p r))
        ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hbr_ge⟩
    have hv_bound : (b r / (r : ℝ)) * (v r) ^ 2 ≤
        ((a + (r : ℝ)) ^ 2 - (b r) ^ 2) / (4 * a * (r : ℝ)) := by
      have h1 : dist (rayProj hcat o (g n • o) R') (rayProj hcat o (g n • p r) R') ^ 2 ≤
          (R.1 ^ 2 / (a * b r)) * ((a + (r : ℝ)) ^ 2 - (b r) ^ 2) := by
        rw [← hα_gn, ← hβ_gn, (hiso (g n)).dist_eq]
        refine (hcat2.trans_eq hcat2_alg).trans ?_
        exact mul_le_mul_of_nonneg_left (by linarith only [htri_neg]) (by positivity)
      have h4R : 0 < (2 * R.1) ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 h4R.le)
        (div_nonneg hbr_pos.le hr_pos.le)
      have halg : (b r / (r : ℝ)) *
          ((R.1 ^ 2 / (a * b r)) * ((a + (r : ℝ)) ^ 2 - (b r) ^ 2) / (2 * R.1) ^ 2) =
          ((a + (r : ℝ)) ^ 2 - (b r) ^ 2) / (4 * a * (r : ℝ)) := by
        field_simp [hRpos.ne', ha_pos.ne', hbr_pos.ne', hr_pos.ne']; ring
      simpa [v, div_pow, halg] using h2
    calc (u n) ^ 2 + (b r / (r : ℝ)) * (v r) ^ 2
        ≤ ((b r) ^ 2 - (a - (r : ℝ)) ^ 2) / (4 * a * (r : ℝ)) +
            ((a + (r : ℝ)) ^ 2 - (b r) ^ 2) / (4 * a * (r : ℝ)) :=
          add_le_add hu_bound hv_bound
      _ = 1 := by field_simp [ha_pos.ne', hr_pos.ne']; ring
  let S₁ := Real.sin (titsAngle ξ p / 2)
  let S₂ := Real.sin (titsAngle η q / 2)
  have hS₁_nn : 0 ≤ S₁ := by simpa [S₁, sin_half_titsAngle] using titsAngle_sup_nonneg ξ p
  have hS₁_le_one : S₁ ≤ 1 := by simpa [S₁, sin_half_titsAngle] using titsAngle_sup_le_one ξ p
  have hS₂_nn : 0 ≤ S₂ := by simpa [S₂, sin_half_titsAngle] using titsAngle_sup_nonneg η q
  have hS₁_le : ∀ R : Set.Ioi (0 : ℝ),
      S₁ ≤ Real.sqrt (1 - (dist (η ⟨R.1, R.2.le⟩) (q ⟨R.1, R.2.le⟩) / (2 * R.1)) ^ 2) := by
    intro R
    rw [show S₁ = ⨆ s : Set.Ioi (0 : ℝ),
      dist (ξ ⟨s.1, s.2.le⟩) (p ⟨s.1, s.2.le⟩) / (2 * s.1) from sin_half_titsAngle ξ p]
    refine ciSup_le fun s => ?_
    have h1 := hsq_sum s R
    rw [← Real.sqrt_sq (titsAngle_ratio_nonneg ξ p s)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hS₂_le : S₂ ≤ Real.sqrt (1 - S₁ ^ 2) := by
    rw [show S₂ = ⨆ R : Set.Ioi (0 : ℝ),
      dist (η ⟨R.1, R.2.le⟩) (q ⟨R.1, R.2.le⟩) / (2 * R.1) from sin_half_titsAngle η q]
    refine ciSup_le fun R => ?_
    have h1 := hS₁_le R
    have hnn : 0 ≤ 1 - (dist (η ⟨R.1, R.2.le⟩) (q ⟨R.1, R.2.le⟩) / (2 * R.1)) ^ 2 := by
      have := hsq_sum ⟨1, zero_lt_one⟩ R
      nlinarith [sq_nonneg (dist (ξ ⟨1, zero_le_one⟩) (p ⟨1, zero_le_one⟩) / (2 * (1 : ℝ)))]
    have hsq : S₁ ^ 2 ≤ 1 - (dist (η ⟨R.1, R.2.le⟩) (q ⟨R.1, R.2.le⟩) / (2 * R.1)) ^ 2 := by
      have := pow_le_pow_left₀ hS₁_nn h1 2
      rwa [Real.sq_sqrt hnn] at this
    rw [← Real.sqrt_sq (titsAngle_ratio_nonneg η q R)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hβ0 : 0 ≤ titsAngle η q / 2 := by linarith [titsAngle_nonneg η q]
  have hβ1 : titsAngle η q / 2 ≤ Real.pi / 2 := by linarith [titsAngle_le_pi η q]
  have hcos_nn : 0 ≤ Real.cos (titsAngle η q / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ1⟩
  have hS₁_le1 : S₁ ^ 2 ≤ 1 := by nlinarith
  have hsq_tot : S₁ ^ 2 + S₂ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hS₂_nn hS₂_le 2
    rw [Real.sq_sqrt (by linarith)] at this
    linarith
  have hS₁_cos : S₁ ≤ Real.cos (titsAngle η q / 2) := by
    have hcsq : S₁ ^ 2 ≤ Real.cos (titsAngle η q / 2) ^ 2 := by
      rw [Real.cos_sq']
      dsimp [S₂] at hsq_tot
      linarith
    nlinarith [sq_nonneg (Real.cos (titsAngle η q / 2) - S₁)]
  rw [← Real.sin_pi_div_two_sub] at hS₁_cos
  have harc := Real.arcsin_le_arcsin hS₁_cos
  have hα0 : 0 ≤ titsAngle ξ p / 2 := by linarith [titsAngle_nonneg ξ p]
  have hα1 : titsAngle ξ p / 2 ≤ Real.pi / 2 := by linarith [titsAngle_le_pi ξ p]
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hα1,
    Real.arcsin_sin (by linarith) (by linarith)] at harc
  linarith

/-- Lemma 2.1(6) (Radius inequality): If `M ⊆ ∂X` is closed and `G`-invariant, and
`η ∈ GDualSet G o ξ`, then for every `p ∈ M` there exists `q ∈ M` with
`∠_T(ξ, p) + ∠_T(η, q) ≤ π`. -/
lemma lemma_2_1_radius (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) {o : X}
    {M : Set (GeodesicRay o)} (hM_cl : IsClosed M) (hM_inv : IsBoundaryInvariant G o M)
    {ξ η : GeodesicRay o} (hdual : IsGDual G o ξ η) {p : GeodesicRay o} (hp : p ∈ M) :
    ∃ q ∈ M, titsAngle ξ p + titsAngle η q ≤ Real.pi := by
  have : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  rcases hdual with ⟨g, hg1, hg2⟩
  have hact_mem : ∀ n : ℕ, boundaryAct hcat hiso o (g n) p ∈ M :=
    fun n => (isBoundaryInvariant_iff_boundaryAct hcat hiso o M).mp hM_inv (g n) p hp
  obtain ⟨q, hqM, φ, hφ, hqlim⟩ := hM_cl.isCompact.tendsto_subseq hact_mem
  refine ⟨q, hqM, lemma_2_1_pi_convergence hcat hiso
    (tendstoRay_comp hcat hg1 hφ.tendsto_atTop)
    (tendstoRay_comp hcat hg2 hφ.tendsto_atTop) hqlim⟩

/-- Lemma 2.2 (Ballmann's closing lemma for `G`-dual rank-one line endpoints). -/
lemma lemma_2_2_closing {Y : Type u} [MetricSpace Y] [ProperSpace Y] (y₀ : Y) (hcat : IsCAT0 Y)
    {H : Type u} [Group H] [MulAction H Y]
    (hiso : ∀ g : H, Isometry (fun y : Y => g • y))
    (hpub : BoundaryPublishedInputs.{u})
    {c : ℝ → Y} {η ξ : GeodesicRay y₀}
    (hc : IsRankOneLine c) (hend : LineHasEndpoints c η ξ) (hdual : IsGDual H y₀ η ξ) :
    ∃ g : H, IsRankOneIsometry Y g :=
  hpub.closing_lemma y₀ hcat hiso c η ξ hc hend hdual

end Lemma21

/-! ### Section 2.2: Reduction `(R0)–(R3)` (Lemma 2.3) -/

section Lemma23

/-- Transfer of `IsNontrivialSphericalJoin` across an angle-preserving bijection. -/
lemma isNontrivialSphericalJoin_of_equiv {Z₁ Z₂ : Type*} {d₁ : Z₁ → Z₁ → ℝ} {d₂ : Z₂ → Z₂ → ℝ}
    (e : Z₁ ≃ Z₂) (he : ∀ x y : Z₁, d₂ (e x) (e y) = d₁ x y)
    (hj : IsNontrivialSphericalJoin Z₁ d₁) :
    IsNontrivialSphericalJoin Z₂ d₂ := by
  rcases hj with ⟨A, B, hA, hB, hbnd, joinPt, h0, hpi2, hsurj, hcos⟩
  refine ⟨e '' A, e '' B, hA.image e, hB.image e, ?_, ?_⟩
  · intro x y
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    rw [he]
    exact hbnd x' y'
  · have hmemA : ∀ a : ↥(e '' A), e.symm a.1 ∈ A := by
      rintro ⟨_, x, hx, rfl⟩; simpa using hx
    have hmemB : ∀ b : ↥(e '' B), e.symm b.1 ∈ B := by
      rintro ⟨_, y, hy, rfl⟩; simpa using hy
    refine ⟨fun a b t => e (joinPt ⟨e.symm a.1, hmemA a⟩ ⟨e.symm b.1, hmemB b⟩ t),
      ?_, ?_, ?_, ?_⟩
    · intro a b; dsimp; rw [h0]; exact e.apply_symm_apply a.1
    · intro a b; dsimp; rw [hpi2]; exact e.apply_symm_apply b.1
    · intro z
      obtain ⟨a, b, t, ht⟩ := hsurj (e.symm z)
      let a' : ↥(e '' A) := ⟨e a.1, Set.mem_image_of_mem e a.2⟩
      let b' : ↥(e '' B) := ⟨e b.1, Set.mem_image_of_mem e b.2⟩
      refine ⟨a', b', t, ?_⟩
      dsimp
      have ha : (⟨e.symm a'.1, hmemA a'⟩ : A) = a := Subtype.ext (e.symm_apply_apply _)
      have hb : (⟨e.symm b'.1, hmemB b'⟩ : B) = b := Subtype.ext (e.symm_apply_apply _)
      rw [ha, hb, ht, e.apply_symm_apply]
    · intro a₁ a₂ b₁ b₂ t₁ t₂
      rw [he, hcos]
      have ha₁ : e (e.symm a₁.1) = a₁.1 := e.apply_symm_apply _
      have ha₂ : e (e.symm a₂.1) = a₂.1 := e.apply_symm_apply _
      have hb₁ : e (e.symm b₁.1) = b₁.1 := e.apply_symm_apply _
      have hb₂ : e (e.symm b₂.1) = b₂.1 := e.apply_symm_apply _
      rw [← he (e.symm a₁.1) (e.symm a₂.1), ← he (e.symm b₁.1) (e.symm b₂.1),
        ha₁, ha₂, hb₁, hb₂]

/-- Transfer of `IsThickIrreducibleSphericalBuilding` across an angle-preserving bijection. -/
lemma isThickIrreducibleSphericalBuilding_of_equiv {Z₁ Z₂ : Type*}
    {d₁ : Z₁ → Z₁ → ℝ} {d₂ : Z₂ → Z₂ → ℝ}
    (e : Z₁ ≃ Z₂) (he : ∀ x y : Z₁, d₂ (e x) (e y) = d₁ x y)
    (hb : IsThickIrreducibleSphericalBuilding Z₁ d₁) :
    IsThickIrreducibleSphericalBuilding Z₂ d₂ := by
  rcases hb with ⟨d, W, A, hd2, hatlas, hirr⟩
  rcases hatlas with ⟨hd1, hW, hAne, hchart, hWinv, hover, hapt, hthick, htri⟩
  refine ⟨d, W, (fun ι => e ∘ ι) '' A, hd2, ⟨hd1, hW, hAne.image _, ?_, ?_, ?_, ?_, ?_, ?_⟩, hirr⟩
  · rintro _ ⟨ι, hι, rfl⟩ u v
    dsimp
    rw [he, hchart ι hι u v]
  · rintro _ ⟨ι, hι, rfl⟩ w hw
    exact ⟨fun u => ι (applyOrth w u), hWinv ι hι w hw, rfl⟩
  · rintro _ ⟨ι₁, hι₁, rfl⟩ _ ⟨ι₂, hι₂, rfl⟩
    obtain ⟨hconv, w, hw, hcoord⟩ := hover ι₁ hι₁ ι₂ hι₂
    have hpre : ((e ∘ ι₁) ⁻¹' Set.range (e ∘ ι₂)) = (ι₁ ⁻¹' Set.range ι₂) := by
      ext u
      simp [e.injective.eq_iff]
    refine ⟨hpre ▸ hconv, w, hw, fun u hu => ?_⟩
    dsimp at hu ⊢
    have hu' : u ∈ (e ∘ ι₁) ⁻¹' Set.range (e ∘ ι₂) := hu
    rw [hpre] at hu'
    exact congrArg e (hcoord u hu')
  · intro x y
    obtain ⟨ι, hι, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hapt (e.symm x) (e.symm y)
    refine ⟨e ∘ ι, ⟨ι, hι, rfl⟩, ⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · dsimp; rw [hu, e.apply_symm_apply]
    · dsimp; rw [hv, e.apply_symm_apply]
  · intro ι' hι' v₀ hv₀ α hα
    rcases hι' with ⟨ι, hι, rfl⟩
    dsimp only
    intro hpanel
    obtain ⟨ι₁, hι₁, ι₂, hι₂, ι₃, hι₃, hs₁, hs₂, hs₃, hne₁₂, hne₁₃, hne₂₃⟩ :=
      hthick ι hι v₀ hv₀ α hα hpanel
    refine ⟨e ∘ ι₁, ⟨ι₁, hι₁, rfl⟩, e ∘ ι₂, ⟨ι₂, hι₂, rfl⟩, e ∘ ι₃, ⟨ι₃, hι₃, rfl⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.image_comp, Set.image_comp]; exact Set.image_mono hs₁
    · rw [Set.image_comp, Set.image_comp]; exact Set.image_mono hs₂
    · rw [Set.image_comp, Set.image_comp]; exact Set.image_mono hs₃
    · rw [Set.image_comp, Set.image_comp]; exact fun h => hne₁₂ (e.injective.image_injective h)
    · rw [Set.image_comp, Set.image_comp]; exact fun h => hne₁₃ (e.injective.image_injective h)
    · rw [Set.image_comp, Set.image_comp]; exact fun h => hne₂₃ (e.injective.image_injective h)
  · intro x y z
    have hx := e.apply_symm_apply x
    have hy := e.apply_symm_apply y
    have hz := e.apply_symm_apply z
    rw [← hx, ← hy, ← hz, he, he, he]
    exact htri _ _ _

/-- The subgroup generated by a countable subset of a group is countable. -/
lemma countable_subgroup_closure {G : Type*} [Group G] (S : Set G) (hS : S.Countable) :
    Countable (Subgroup.closure S) := by
  have : Countable S := hS.to_subtype
  let step : S × Bool → G := fun p => if p.2 then p.1.1 else (p.1.1)⁻¹
  let eval : List (S × Bool) → G := fun l => (l.map step).prod
  have hmul : ∀ l₁ l₂, eval (l₁ ++ l₂) = eval l₁ * eval l₂ := by
    intro l₁ l₂; simp [eval, List.map_append, List.prod_append]
  have hinv : ∀ l, ∃ l', eval l' = (eval l)⁻¹ := by
    intro l
    induction l with
    | nil => exact ⟨[], by simp [eval]⟩
    | cons p tl ih =>
      rcases ih with ⟨l', hl'⟩
      refine ⟨l' ++ [(p.1, !p.2)], ?_⟩
      rw [hmul, hl']
      cases h : p.2 <;> simp [eval, step, h, mul_inv_rev]
  let K : Subgroup G := {
    carrier := Set.range eval
    mul_mem' := by rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, hmul l₁ l₂⟩
    one_mem' := ⟨[], rfl⟩
    inv_mem' := by rintro _ ⟨l, rfl⟩; exact hinv l
  }
  have hSK : S ⊆ (K : Set G) := fun s hs => ⟨[(⟨s, hs⟩, true)], by simp [eval, step]⟩
  have hsub : (Subgroup.closure S : Set G) ⊆ Set.range eval := (Subgroup.closure_le K).mpr hSK
  exact ((Set.countable_range eval).mono hsub).to_subtype

/-- Lemma 2.3 `(R0)`: Constructs a countable subgroup `H ≤ G` whose action approximates `G`
arbitrarily closely on every finite subset of `X`, and exports the four consequences needed
downstream: countability, cocompactness, absence of boundary fixed points, and absence of
rank-one isometries. -/
lemma lemma_2_3_countable_dense {X : Type u} [MetricSpace X] [ProperSpace X] (o : X)
    (hcat : IsCAT0 X)
    {G : Type u} [Group G] [MulAction G X]
    (hcoc : IsCocompactAction G X)
    (hnofix : ¬ FixesBoundaryPoint G o)
    (hnorank1 : ¬ ∃ g : G, IsRankOneIsometry X g) :
    ∃ H : Subgroup G,
      Countable H ∧
      IsCocompactAction H X ∧
      ¬ FixesBoundaryPoint H o ∧
      (¬ ∃ h : H, IsRankOneIsometry X h) := by
  rcases hcoc with ⟨hiso, K, hK_comp, hK_cov⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD_cnt.to_subtype
  let ev : G → (D → X) := fun g d => g • d.1
  obtain ⟨S₀, hS₀_cnt, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense (Set.range ev)
  have : Countable S₀ := hS₀_cnt.to_subtype
  let S : Set G := Set.range (fun z : S₀ => Classical.choose z.1.2)
  let H : Subgroup G := Subgroup.closure S
  have hH_cnt : Countable H := countable_subgroup_closure S (Set.countable_range _)
  have hisoH : ∀ h : H, Isometry (fun x : X => h • x) := fun h => hiso h.1
  have happrox : ∀ (g : G) (F : Finset X) {ε : ℝ}, 0 < ε →
      ∃ h : H, ∀ x ∈ F, dist (h • x) (g • x) < ε := by
    intro g F ε hε
    have hd_ex : ∀ x : X, ∃ d ∈ D, dist x d < ε / 3 := by
      intro x
      obtain ⟨d, hdb, hdD⟩ := Metric.dense_iff.mp hD_dense x (ε / 3) (by linarith)
      exact ⟨d, hdD, by rw [dist_comm]; exact Metric.mem_ball.mp hdb⟩
    choose dFun hd_mem hd_dist using hd_ex
    let U : Set (D → X) :=
      ⋂ x ∈ F, {f : D → X | dist (f ⟨dFun x, hd_mem x⟩) (g • dFun x) < ε / 3}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun x _ =>
        isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
    have hU_mem : ev g ∈ U := Set.mem_iInter₂.mpr fun x _ => by
      dsimp [ev]; rw [dist_self]; linarith
    have hV_open : IsOpen (Subtype.val ⁻¹' U : Set (Set.range ev)) :=
      hU_open.preimage continuous_subtype_val
    obtain ⟨y, hyV, hyS₀⟩ :=
      hS₀_dense.inter_open_nonempty (Subtype.val ⁻¹' U) hV_open ⟨⟨ev g, ⟨g, rfl⟩⟩, hU_mem⟩
    let g₀ : G := Classical.choose y.2
    have hg₀_eq : ev g₀ = y.1 := Classical.choose_spec y.2
    have hg₀_H : g₀ ∈ H := Subgroup.subset_closure ⟨⟨y, hyS₀⟩, rfl⟩
    refine ⟨⟨g₀, hg₀_H⟩, fun x hx => ?_⟩
    have hmid : dist (g₀ • dFun x) (g • dFun x) < ε / 3 := by
      have hyU : y.1 ∈ U := hyV
      rw [← hg₀_eq] at hyU
      exact Set.mem_iInter₂.mp hyU x hx
    have h1 : dist (g₀ • x) (g₀ • dFun x) < ε / 3 := by
      rw [(hiso g₀).dist_eq]; exact hd_dist x
    have h2 : dist (g • dFun x) (g • x) < ε / 3 := by
      rw [(hiso g).dist_eq, dist_comm]; exact hd_dist x
    change dist (g₀ • x) (g • x) < ε
    calc dist (g₀ • x) (g • x)
        ≤ dist (g₀ • x) (g₀ • dFun x) + dist (g₀ • dFun x) (g • dFun x) +
            dist (g • dFun x) (g • x) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  refine ⟨H, hH_cnt, ?_, ?_, ?_⟩
  · refine ⟨hisoH, ?_⟩
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall o
    refine ⟨Metric.closedBall o (R + 1), isCompact_closedBall o (R + 1), fun x => ?_⟩
    obtain ⟨g, k, hkK, hgk⟩ := hK_cov x
    obtain ⟨h, hh⟩ := happrox g {k} zero_lt_one
    have hdist_k : dist (h • k) x < 1 := by
      rw [← hgk]; exact hh k (Finset.mem_singleton_self k)
    refine ⟨h, h⁻¹ • x, ?_, smul_inv_smul h x⟩
    rw [Metric.mem_closedBall]
    have h1 : dist (h⁻¹ • x) k < 1 := by
      have heq : dist (h⁻¹ • x) k = dist x (h • k) := by
        have := (hisoH h).dist_eq (h⁻¹ • x) k
        rw [smul_inv_smul] at this
        exact this.symm
      rw [heq, dist_comm]
      exact hdist_k
    have h2 : dist k o ≤ R := Metric.mem_closedBall.mp (hR hkK)
    linarith [dist_triangle (h⁻¹ • x) k o]
  · classical
    intro hfixH
    rcases (fixesBoundaryPoint_iff hcat hisoH o).mp hfixH with ⟨ξ, hξ⟩
    apply hnofix
    refine ⟨ξ, fun g => ⟨dist o (g • o) + 2, fun t => ?_⟩⟩
    obtain ⟨h, hh⟩ := happrox g ({o, ξ t} : Finset X) zero_lt_one
    have hho : dist (h • o) (g • o) < 1 := hh o (by simp)
    have hht : dist (h • ξ t) (g • ξ t) < 1 := hh (ξ t) (by simp)
    have h_bdd_h : dist (ξ t) (h • ξ t) ≤ dist o (h • o) := by
      simpa [hξ h] using dist_boundaryAct_le hcat hisoH o h ξ t
    have htri1 := dist_triangle (ξ t) (h • ξ t) (g • ξ t)
    have htri2 := dist_triangle o (g • o) (h • o)
    rw [dist_comm (g • o) (h • o)] at htri2
    linarith
  · rintro ⟨h, c, hc, s, hs, htr⟩
    exact hnorank1 ⟨h.1, c, hc, s, hs, htr⟩

/-- Lemma 2.3 `(R1)`: Minimal closed convex `H`-invariant subset `X' ⊆ X` and `titsAngle`-preserving
boundary equivalence `GeodesicRay o' ≃ GeodesicRay o`. -/
lemma lemma_2_3_minimal_subset {X : Type u} [MetricSpace X] [ProperSpace X] (o : X)
    (hcat : IsCAT0 X) (hunb : ¬ Bornology.IsBounded (Set.univ : Set X))
    {H : Type u} [Group H] [MulAction H X]
    (hcoc : IsCocompactAction H X)
    (hnofix : ¬ FixesBoundaryPoint H o)
    (hnorank1 : ¬ ∃ h : H, IsRankOneIsometry X h) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (o' : Y) (_ : MulAction H Y)
      (E : GeodesicRay o' ≃ GeodesicRay o),
      IsCAT0 Y ∧
      ¬ Bornology.IsBounded (Set.univ : Set Y) ∧
      IsCocompactAction H Y ∧
      IsMinimalAction H Y ∧
      ¬ FixesBoundaryPoint H o' ∧
      (¬ ∃ h : H, IsRankOneIsometry Y h) ∧
      (∀ η₁ η₂ : GeodesicRay o', titsAngle (E η₁) (E η₂) = titsAngle η₁ η₂) := by
  rcases hcoc with ⟨hiso, K_H, hKH_comp, hKH_cov⟩
  let 𝒮 : Set (Set X) :=
    {C | C.Nonempty ∧ IsClosed C ∧ IsGeodesicallyConvex C ∧ ∀ h : H, ∀ x ∈ C, h • x ∈ C}
  have huniv : (Set.univ : Set X) ∈ 𝒮 :=
    ⟨⟨o, trivial⟩, isClosed_univ, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  have hmeet_KH : ∀ C ∈ 𝒮, (C ∩ K_H).Nonempty := by
    intro C hC
    obtain ⟨x, hx⟩ := hC.1
    obtain ⟨h, k, hkKH, hhk⟩ := hKH_cov x
    refine ⟨k, ?_, hkKH⟩
    have : h⁻¹ • x = k := by rw [← hhk, inv_smul_smul]
    rw [← this]
    exact hC.2.2.2 h⁻¹ x hx
  have hzorn := zorn_superset_nonempty 𝒮 (fun c hc𝒮 hchain hcne => by
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun C hC => Set.sInter_subset_of_mem hC⟩
    · have : Nonempty c := hcne.to_subtype
      let t : c → Set X := fun C => C.1 ∩ K_H
      have hdir : Directed (· ⊇ ·) t := fun C₁ C₂ => by
        rcases hchain.total C₁.2 C₂.2 with h | h
        · exact ⟨C₁, Set.inter_subset_inter_left _ Set.Subset.rfl, Set.inter_subset_inter_left _ h⟩
        · exact ⟨C₂, Set.inter_subset_inter_left _ h, Set.inter_subset_inter_left _ Set.Subset.rfl⟩
      have hne_t : ∀ i : c, (t i).Nonempty := fun i => hmeet_KH i.1 (hc𝒮 i.2)
      have hcp_t : ∀ i : c, IsCompact (t i) := fun i => hKH_comp.inter_left (hc𝒮 i.2).2.1
      have hcl_t : ∀ i : c, IsClosed (t i) := fun i => (hc𝒮 i.2).2.1.inter hKH_comp.isClosed
      obtain ⟨z, hz⟩ :=
        IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hne_t hcp_t hcl_t
      exact ⟨z, fun C hC => (Set.mem_iInter.mp hz ⟨C, hC⟩).1⟩
    · exact isClosed_sInter fun C hC => (hc𝒮 hC).2.1
    · intro x hx y hy γ hγ s hs C hC
      exact (hc𝒮 hC).2.2.1 x (hx C hC) y (hy C hC) γ hγ s hs
    · intro h x hx C hC
      exact (hc𝒮 hC).2.2.2 h x (hx C hC)) Set.univ huniv
  rcases hzorn with ⟨X', -, ⟨hX'_ne, hX'_cl, hX'_conv, hX'_inv⟩, hX'_min_raw⟩
  have hX'_min : ∀ C : Set X, C ⊆ X' → C.Nonempty → IsClosed C → IsGeodesicallyConvex C →
      (∀ h : H, ∀ x ∈ C, h • x ∈ C) → C = X' := fun C hsub hne hcl hcv hinv =>
    Set.Subset.antisymm hsub (hX'_min_raw ⟨hne, hcl, hcv, hinv⟩ hsub)
  let Y : Type u := ↥X'
  have hpropY : ProperSpace Y := ProperSpace.of_isClosed hX'_cl
  let o' : Y := ⟨Classical.choose hX'_ne, Classical.choose_spec hX'_ne⟩
  let actY : MulAction H Y := {
    smul := fun h y => ⟨h • y.1, hX'_inv h y.1 y.2⟩
    one_smul := fun y => Subtype.ext (one_smul H y.1)
    mul_smul := fun h₁ h₂ y => Subtype.ext (mul_smul h₁ h₂ y.1)
  }
  let _ : MulAction H Y := actY
  have hisoY : ∀ h : H, Isometry (fun y : Y => h • y) := fun h =>
    Isometry.of_dist_eq fun y₁ y₂ => (hiso h).dist_eq y₁.1 y₂.1
  have hcatY : IsCAT0 Y := by
    refine ⟨fun x y => ?_, fun x y z γ η hγ hη t ht u hu => ?_⟩
    · let γ₀ := geoSeg hcat x.1 y.1
      have hγ₀ := geoSeg_spec hcat x.1 y.1
      let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
      have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc (0 : ℝ) 1 :=
        fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hclamp_id : ∀ s ∈ Set.Icc (0 : ℝ) 1, clamp s = s := fun s hs => by
        dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
      refine ⟨fun s => ⟨γ₀ (clamp s), hX'_conv x.1 x.2 y.1 y.2 γ₀ hγ₀ _ (hclamp_mem s)⟩,
        Subtype.ext ?_, Subtype.ext ?_, fun s hs t ht => ?_⟩
      · dsimp [γ₀]; rw [hclamp_id 0 ⟨le_rfl, zero_le_one⟩, hγ₀.1]
      · dsimp [γ₀]; rw [hclamp_id 1 ⟨zero_le_one, le_rfl⟩, hγ₀.2.1]
      · change dist (γ₀ (clamp s)) (γ₀ (clamp t)) = |s - t| * dist x.1 y.1
        rw [hclamp_id s hs, hclamp_id t ht, hγ₀.2.2 s hs t ht]
    · have hγX : IsGeodesicSegment x.1 y.1 (fun s => (γ s).1) :=
        ⟨congrArg Subtype.val hγ.1, congrArg Subtype.val hγ.2.1, hγ.2.2⟩
      have hηX : IsGeodesicSegment x.1 z.1 (fun s => (η s).1) :=
        ⟨congrArg Subtype.val hη.1, congrArg Subtype.val hη.2.1, hη.2.2⟩
      exact hcat.2 x.1 y.1 z.1 _ _ hγX hηX t ht u hu
  obtain ⟨R_raw, hR_raw⟩ := hKH_comp.isBounded.subset_closedBall o'.1
  let R₀ : ℝ := max R_raw 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right _ _
  have hKH_R₀ : ∀ k ∈ K_H, dist k o'.1 ≤ R₀ :=
    fun k hk => (Metric.mem_closedBall.mp (hR_raw hk)).trans (le_max_left _ _)
  have hX_near_Y : ∀ x : X, ∃ y : Y, dist x y.1 ≤ R₀ := by
    intro x
    obtain ⟨h, k, hk, hhk⟩ := hKH_cov x
    refine ⟨h • o', ?_⟩
    change dist x (h • o'.1) ≤ R₀
    rw [← hhk, (hiso h).dist_eq]
    exact hKH_R₀ k hk
  have hunbY : ¬ Bornology.IsBounded (Set.univ : Set Y) := by
    intro hbddY
    obtain ⟨B, hB⟩ := hbddY.subset_closedBall o'
    apply hunb
    rw [Metric.isBounded_iff_subset_closedBall o'.1]
    refine ⟨R₀ + B, fun x _ => ?_⟩
    obtain ⟨y, hy⟩ := hX_near_Y x
    have hyB : dist y.1 o'.1 ≤ B := Metric.mem_closedBall.mp (hB (Set.mem_univ y))
    rw [Metric.mem_closedBall]
    linarith [dist_triangle x y.1 o'.1]
  have hcocY : IsCocompactAction H Y := by
    refine ⟨hisoY, Metric.closedBall o' R₀, isCompact_closedBall o' R₀, fun y => ?_⟩
    obtain ⟨h, k, hkKH, hhk⟩ := hKH_cov y.1
    have hkX' : k ∈ X' := by
      have : h⁻¹ • y.1 = k := by rw [← hhk, inv_smul_smul]
      rw [← this]
      exact hX'_inv h⁻¹ y.1 y.2
    refine ⟨h, ⟨k, hkX'⟩, ?_, Subtype.ext hhk⟩
    rw [Metric.mem_closedBall]
    exact hKH_R₀ k hkKH
  have hminY : IsMinimalAction H Y := by
    intro C hC_ne hC_cl hC_cv hC_inv
    let C' : Set X := Subtype.val '' C
    have hC'_sub : C' ⊆ X' := by rintro _ ⟨y, -, rfl⟩; exact y.2
    have hC'_ne : C'.Nonempty := hC_ne.image Subtype.val
    have hC'_cl : IsClosed C' := hX'_cl.isClosedMap_subtype_val C hC_cl
    have hC'_cv : IsGeodesicallyConvex C' := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ γ hγ t ht
      let γY := geoSeg hcatY y₁ y₂
      have hγY := geoSeg_spec hcatY y₁ y₂
      have hmemY : γY t ∈ C := hC_cv y₁ hy₁ y₂ hy₂ γY hγY t ht
      have hγYX : IsGeodesicSegment y₁.1 y₂.1 (fun s => (γY s).1) :=
        ⟨congrArg Subtype.val hγY.1, congrArg Subtype.val hγY.2.1, hγY.2.2⟩
      have heq := seg_unique hcat hγ hγYX ht
      rw [heq]
      exact ⟨γY t, hmemY, rfl⟩
    have hC'_inv : ∀ h : H, ∀ x ∈ C', h • x ∈ C' := by
      rintro h _ ⟨y, hy, rfl⟩
      exact ⟨h • y, hC_inv h y hy, rfl⟩
    have hEq : C' = X' := hX'_min C' hC'_sub hC'_ne hC'_cl hC'_cv hC'_inv
    ext y
    simp only [Set.mem_univ, iff_true]
    have hyC' : y.1 ∈ C' := hEq.symm ▸ y.2
    rcases hyC' with ⟨y', hy', hy_eq⟩
    have : y' = y := Subtype.ext hy_eq
    rwa [← this]
  let castRay : GeodesicRay o' → GeodesicRay o'.1 := fun η =>
    ⟨fun t => (η t).1, congrArg Subtype.val η.map_zero', fun s t => η.dist_eq s t⟩
  let toX : GeodesicRay o' → GeodesicRay o := fun η =>
    Classical.choose (exists_asymptotic_ray_basepoint hcat o o'.1 (castRay η))
  have htoX_spec : ∀ (η : GeodesicRay o') (t : NNReal),
      dist (toX η t) ((η t).1) ≤ dist o o'.1 :=
    fun η t => Classical.choose_spec (exists_asymptotic_ray_basepoint hcat o o'.1 (castRay η)) t
  have hex_Y : ∀ ξ : GeodesicRay o,
      ∃ η : GeodesicRay o', ∀ t : NNReal, dist ((η t).1) (ξ t) ≤ dist o'.1 o + R₀ := by
    intro ξ
    choose y hy using fun n : ℕ => hX_near_Y (ξ (n : NNReal))
    have hinf : Tendsto (fun n : ℕ => dist o' (y n)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (B + dist o o'.1 + R₀)
      refine ⟨N, fun n hn => ?_⟩
      have hξn : dist o (ξ (n : NNReal)) = (n : ℝ) := by simpa using ray_dist_zero ξ (n : NNReal)
      have h1 := dist_triangle o o'.1 (y n).1
      have h2 := dist_triangle o (y n).1 (ξ (n : NNReal))
      rw [dist_comm (y n).1 (ξ (n : NNReal))] at h2
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hd_eq : dist o' (y n) = dist o'.1 (y n).1 := rfl
      rw [hd_eq]
      linarith [hy n]
    obtain ⟨φ, η, hφ, hlim⟩ := exists_tendstoRay_subseq hcatY hinf
    refine ⟨η, fun t => ?_⟩
    have hlim_t := continuous_subtype_val.continuousAt.tendsto.comp
      (((tendstoRay_iff_rayProj hcatY).mp hlim).2 t)
    have hdist_lim : Tendsto (fun k => dist ((rayProj hcatY o' (y (φ k)) t).1) (ξ t))
        atTop (nhds (dist ((η t).1) (ξ t))) := hlim_t.dist tendsto_const_nhds
    let D₀ : ℝ := dist o'.1 o + R₀
    have h_rhs_lim : Tendsto (fun k : ℕ => D₀ + ((t : ℝ) / (φ k : ℝ)) * D₀) atTop (nhds D₀) := by
      have hdiv : Tendsto (fun k : ℕ => ((t : ℝ) / (φ k : ℝ)) * D₀) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => (t : ℝ) / (φ k : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
        simpa using h1.mul tendsto_const_nhds
      simpa using tendsto_const_nhds.add hdiv
    refine le_of_tendsto_of_tendsto hdist_lim h_rhs_lim ?_
    filter_upwards [(tendsto_atTop.mp hφ.tendsto_atTop) (Nat.ceil (t : ℝ) + 1),
      (tendsto_atTop.mp ((tendstoRay_iff_rayProj hcatY).mp hlim).1) ((t : ℝ) + 1)] with k hk_φ hk_d
    have ht_le : (t : ℝ) ≤ (φ k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk_φ)
    have hφ_pos : (0 : ℝ) < (φ k : ℝ) := by
      have : 1 ≤ φ k := le_trans (Nat.le_add_left 1 _) hk_φ
      exact_mod_cast this
    let m : NNReal := (φ k : NNReal)
    let d_k : ℝ := dist o' (y (φ k))
    have hk_d' : (t : ℝ) + 1 ≤ d_k := hk_d
    have hdk_pos : 0 < d_k := lt_of_lt_of_le (by linarith [t.coe_nonneg]) hk_d'
    have ht_dk : (t : ℝ) ≤ d_k := by linarith
    have hsegY := geoSeg_spec hcatY o' (y (φ k))
    have hseg1 : IsGeodesicSegment o'.1 (y (φ k)).1 (fun u => (geoSeg hcatY o' (y (φ k)) u).1) :=
      ⟨congrArg Subtype.val hsegY.1, congrArg Subtype.val hsegY.2.1, hsegY.2.2⟩
    have hseg2 := seg_of_ray ξ m
    have hm_pos : (0 : ℝ) < (m : ℝ) := hφ_pos
    have hu : (t : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.coe_nonneg hm_pos.le, (div_le_one hm_pos).mpr ht_le⟩
    have hconv := cat0_dist_convex hcat hseg1 hseg2 hu
    have hζu : Real.toNNReal ((t : ℝ) / (m : ℝ) * (m : ℝ)) = t := by
      rw [div_mul_cancel₀ _ hm_pos.ne', Real.toNNReal_coe]
    rw [hζu] at hconv
    have hconv' : dist ((geoSeg hcatY o' (y (φ k)) ((t : ℝ) / m)).1) (ξ t) ≤ D₀ := by
      have hy_m : dist (y (φ k)).1 (ξ m) ≤ R₀ := by
        rw [dist_comm]; exact hy (φ k)
      have h1 : (1 - (t : ℝ) / m) * dist o'.1 o + ((t : ℝ) / m) * dist (y (φ k)).1 (ξ m) ≤
          (1 - (t : ℝ) / m) * dist o'.1 o + ((t : ℝ) / m) * R₀ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hy_m hu.1) _
      have h2 : (1 - (t : ℝ) / m) * dist o'.1 o + ((t : ℝ) / m) * R₀ ≤ dist o'.1 o + R₀ := by
        nlinarith [hu.1, hu.2, dist_nonneg (x := o'.1) (y := o), hR₀_nn]
      exact (hconv.trans h1).trans h2
    have hmin : min 1 ((t : ℝ) / d_k) = (t : ℝ) / d_k :=
      min_eq_right ((div_le_one hdk_pos).mpr ht_dk)
    have hseg_diff : dist ((rayProj hcatY o' (y (φ k)) t).1)
        ((geoSeg hcatY o' (y (φ k)) ((t : ℝ) / m)).1) ≤ ((t : ℝ) / m) * D₀ := by
      change dist (rayProj hcatY o' (y (φ k)) t) (geoSeg hcatY o' (y (φ k)) ((t : ℝ) / m)) ≤ _
      rw [rayProj, hmin, hsegY.2.2 _ ⟨div_nonneg t.coe_nonneg hdk_pos.le, (div_le_one hdk_pos).mpr ht_dk⟩
        _ hu]
      have hdm : |d_k - (m : ℝ)| ≤ D₀ := by
        have hξm : dist o (ξ m) = (m : ℝ) := ray_dist_zero ξ m
        have hdk_eq : d_k = dist o'.1 (y (φ k)).1 := rfl
        have h1 : d_k ≤ (m : ℝ) + D₀ := by
          have ht4 := dist_triangle4 o'.1 o (ξ m) (y (φ k)).1
          rw [hξm, ← hdk_eq] at ht4
          linarith [hy (φ k)]
        have h2 : (m : ℝ) ≤ d_k + D₀ := by
          have ht4 := dist_triangle4 o o'.1 (y (φ k)).1 (ξ m)
          rw [hξm, dist_comm o o'.1, dist_comm (y (φ k)).1 (ξ m), ← hdk_eq] at ht4
          linarith [hy (φ k)]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have halg : |(t : ℝ) / d_k - (t : ℝ) / (m : ℝ)| * d_k = ((t : ℝ) / (m : ℝ)) * |d_k - (m : ℝ)| := by
        have heq : (t : ℝ) / d_k - (t : ℝ) / (m : ℝ) = -(((t : ℝ) / (m : ℝ)) * (d_k - (m : ℝ)) / d_k) := by
          field_simp [hdk_pos.ne', hm_pos.ne']; ring
        rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg (div_nonneg t.coe_nonneg hm_pos.le),
          abs_of_pos hdk_pos, div_mul_cancel₀ _ hdk_pos.ne']
      rw [halg]
      exact mul_le_mul_of_nonneg_left hdm (div_nonneg t.coe_nonneg hm_pos.le)
    calc dist ((rayProj hcatY o' (y (φ k)) t).1) (ξ t)
        ≤ dist ((rayProj hcatY o' (y (φ k)) t).1) ((geoSeg hcatY o' (y (φ k)) ((t : ℝ) / m)).1) +
            dist ((geoSeg hcatY o' (y (φ k)) ((t : ℝ) / m)).1) (ξ t) := dist_triangle _ _ _
      _ ≤ ((t : ℝ) / m) * D₀ + D₀ := add_le_add hseg_diff hconv'
      _ = D₀ + ((t : ℝ) / (φ k : ℝ)) * D₀ := by simp [m]; ring
  let toY : GeodesicRay o → GeodesicRay o' := fun ξ => Classical.choose (hex_Y ξ)
  have htoY_spec : ∀ (ξ : GeodesicRay o) (t : NNReal),
      dist ((toY ξ t).1) (ξ t) ≤ dist o'.1 o + R₀ :=
    fun ξ t => Classical.choose_spec (hex_Y ξ) t
  let E : GeodesicRay o' ≃ GeodesicRay o := {
    toFun := toX
    invFun := toY
    left_inv := fun η => by
      refine ray_eq_of_bdd_dist hcatY ⟨(dist o'.1 o + R₀) + dist o o'.1, fun t => ?_⟩
      change dist ((toY (toX η) t).1) ((η t).1) ≤ _
      exact (dist_triangle _ (toX η t) _).trans (add_le_add (htoY_spec (toX η) t) (htoX_spec η t))
    right_inv := fun ξ => by
      refine ray_eq_of_bdd_dist hcat ⟨dist o o'.1 + (dist o'.1 o + R₀), fun t => ?_⟩
      exact (dist_triangle _ ((toY ξ t).1) _).trans (add_le_add (htoX_spec (toY ξ) t) (htoY_spec ξ t))
  }
  have hE_angle : ∀ η₁ η₂ : GeodesicRay o', titsAngle (E η₁) (E η₂) = titsAngle η₁ η₂ :=
    fun η₁ η₂ => titsAngle_eq_of_bdd_dist hcat hcatY Subtype.val isometry_subtype_coe
      ⟨dist o o'.1, fun t => by rw [dist_comm]; exact htoX_spec η₁ t⟩
      ⟨dist o o'.1, fun t => by rw [dist_comm]; exact htoX_spec η₂ t⟩
  have hfull : HasFullBoundarySubset o X' := fun ξ =>
    ⟨o'.1, castRay (toY ξ), fun t => (toY ξ t).2,
      dist o'.1 o + R₀, fun t => by rw [dist_comm]; exact htoY_spec ξ t⟩
  have hnofixY : ¬ FixesBoundaryPoint H o' := by
    rintro ⟨η, hη⟩
    apply hnofix
    refine ⟨E η, fun h => ?_⟩
    rcases hη h with ⟨C_h, hCh⟩
    refine ⟨2 * dist o o'.1 + C_h, fun t => ?_⟩
    have h1 : dist (E η t) ((η t).1) ≤ dist o o'.1 := htoX_spec η t
    have h2 : dist ((η t).1) (h • (η t).1) ≤ C_h := hCh t
    have h3 : dist (h • (η t).1) (h • E η t) ≤ dist o o'.1 := by
      rw [(hiso h).dist_eq, dist_comm]; exact htoX_spec η t
    have ht4 := dist_triangle4 (E η t) ((η t).1) (h • (η t).1) (h • E η t)
    linarith
  have hnorank1Y : ¬ ∃ h : H, IsRankOneIsometry Y h := by
    rintro ⟨h, cY, ⟨hcY_line, hcY_nohalf⟩, s, hs, htrY⟩
    let c : ℝ → X := fun t => (cY t).1
    have hc_line : IsGeodesicLine c := hcY_line
    have hc_not_r1 : ¬ IsRankOneLine c := fun hc_r1 =>
      hnorank1 ⟨h, c, hc_r1, s, hs, fun t => congrArg Subtype.val (htrY t)⟩
    have hc_half : BoundsFlatHalfPlane c := by
      by_contra hnh
      exact hc_not_r1 ⟨hc_line, hnh⟩
    rcases hc_half with ⟨f, hf_dist, hf_zero⟩
    have hf_mem := parallel_set_half_plane_proof o hcat X' hX'_cl hX'_conv hfull
      c (fun t => (cY t).2) f hf_dist hf_zero
    exact hcY_nohalf ⟨fun p => ⟨f p, hf_mem p⟩, hf_dist, fun t => Subtype.ext (hf_zero t)⟩
  exact ⟨Y, inferInstance, hpropY, o', actY, E,
    hcatY, hunbY, hcocY, hminY, hnofixY, hnorank1Y, hE_angle⟩

/-- Helper for `(R2)–(R3)`: along scaled integer multiples `c * n` (`c > 0`), the CAT(0)
chord divided by twice the radius (`2 * c * n`) converges to `sin(∠_T(ξ, η) / 2)`. -/
lemma tendsto_sin_half_titsAngle {Y : Type*} [MetricSpace Y] (hcat : IsCAT0 Y) {o' : Y}
    (ξ η : GeodesicRay o') (c : NNReal) (hc : 0 < (c : ℝ)) :
    Tendsto (fun n : ℕ => dist (ξ (c * (n : NNReal))) (η (c * (n : NNReal))) / (2 * (c : ℝ) * (n : ℝ)))
      atTop (nhds (Real.sin (titsAngle ξ η / 2))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S := Real.sin (titsAngle ξ η / 2)
  have hS_eq : S = ⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) :=
    sin_half_titsAngle ξ η
  have hex_t : ∃ t : Set.Ioi (0 : ℝ),
      S - ε < dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) := by
    by_contra hall
    push Not at hall
    have hle : (⨆ t : Set.Ioi (0 : ℝ),
        dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ S - ε := ciSup_le hall
    linarith [hS_eq]
  obtain ⟨t₀, ht₀⟩ := hex_t
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (t₀.1 / (c : ℝ)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hnpos : (0 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le zero_lt_one ((le_trans (le_max_left _ _) hN.le).trans hnN)
  have hcn_pos : 0 < (c : ℝ) * (n : ℝ) := mul_pos hc hnpos
  have ht₀_le : t₀.1 ≤ (c : ℝ) * (n : ℝ) := by
    have h1 : t₀.1 / (c : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (hN.trans_le hnN)
    rw [mul_comm]
    exact ((div_lt_iff₀ hc).mp h1).le
  have hmono := titsAngle_ratio_mono hcat ξ η (s := t₀) (t := ⟨(c : ℝ) * (n : ℝ), hcn_pos⟩) ht₀_le
  have hle_S : dist (ξ ⟨(c : ℝ) * (n : ℝ), hcn_pos.le⟩) (η ⟨(c : ℝ) * (n : ℝ), hcn_pos.le⟩) /
      (2 * ((c : ℝ) * (n : ℝ))) ≤ S := by
    rw [hS_eq]
    exact le_ciSup (titsAngle_ratio_bddAbove ξ η) ⟨(c : ℝ) * (n : ℝ), hcn_pos⟩
  have hcoe : (⟨(c : ℝ) * (n : ℝ), hcn_pos.le⟩ : NNReal) = c * (n : NNReal) := by
    ext; simp
  rw [hcoe, ← mul_assoc] at hmono hle_S
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Helper for `(R2)–(R3)`: for any two rays `ξ, η` in a CAT(0) space and nonnegative speeds
`c₁, c₂`, `d(ξ(c₁ n), η(c₂ n))² / n² → c₁² + c₂² - 2 c₁ c₂ cos ∠_T(ξ, η)`. -/
lemma tendsto_scaled_ray_dist_sq {Y : Type*} [MetricSpace Y] (hcat : IsCAT0 Y) {o' : Y}
    (ξ η : GeodesicRay o') (c₁ c₂ : NNReal) :
    Tendsto (fun n : ℕ => dist (ξ (c₁ * (n : NNReal))) (η (c₂ * (n : NNReal))) ^ 2 / ((n : ℝ) ^ 2))
      atTop (nhds ((c₁ : ℝ) ^ 2 + (c₂ : ℝ) ^ 2 - 2 * (c₁ : ℝ) * (c₂ : ℝ) * Real.cos (titsAngle ξ η))) := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ c₁ from c₁.coe_nonneg) with hc₁0 | hc₁pos
  · have hc₁' : c₁ = 0 := by ext; exact hc₁0.symm
    subst hc₁'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simp only [zero_mul, ξ.map_zero', ray_dist_zero, NNReal.coe_zero, NNReal.coe_mul,
      NNReal.coe_natCast]
    field_simp [hnpos.ne']; ring
  · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ c₂ from c₂.coe_nonneg) with hc₂0 | hc₂pos
    · have hc₂' : c₂ = 0 := by ext; exact hc₂0.symm
      subst hc₂'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      simp only [zero_mul, η.map_zero', ray_dist_zero_comm, NNReal.coe_zero, NNReal.coe_mul,
        NNReal.coe_natCast]
      field_simp [hnpos.ne']; ring
    · let γ : NNReal → NNReal → ℝ := fun u v =>
        ((u : ℝ) ^ 2 + (v : ℝ) ^ 2 - dist (ξ u) (η v) ^ 2) / (2 * (u : ℝ) * (v : ℝ))
      have hγ_anti : ∀ {u U v V : NNReal},
          0 < (u : ℝ) → (u : ℝ) ≤ U → 0 < (v : ℝ) → (v : ℝ) ≤ V → γ U V ≤ γ u v := by
        intro u U v V hu huU hv hvV
        have hU : 0 < (U : ℝ) := lt_of_lt_of_le hu huU
        have hV : 0 < (V : ℝ) := lt_of_lt_of_le hv hvV
        have hcat_uv := hcat.2 o' (ξ U) (η V)
          (fun t => ξ (Real.toNNReal (t * (U : ℝ))))
          (fun t => η (Real.toNNReal (t * (V : ℝ))))
          (seg_of_ray ξ U) (seg_of_ray η V)
          ((u : ℝ) / U) ⟨div_nonneg hu.le hU.le, (div_le_one hU).mpr huU⟩
          ((v : ℝ) / V) ⟨div_nonneg hv.le hV.le, (div_le_one hV).mpr hvV⟩
        have hsub_u : Real.toNNReal ((u : ℝ) / (U : ℝ) * (U : ℝ)) = u := by
          rw [div_mul_cancel₀ _ hU.ne', Real.toNNReal_coe]
        have hsub_v : Real.toNNReal ((v : ℝ) / (V : ℝ) * (V : ℝ)) = v := by
          rw [div_mul_cancel₀ _ hV.ne', Real.toNNReal_coe]
        rw [hsub_u, hsub_v, ray_dist_zero ξ U, ray_dist_zero η V] at hcat_uv
        have halg : (((u : ℝ) / U) ^ 2 - ((u : ℝ) / U) * ((v : ℝ) / V)) * (U : ℝ) ^ 2 +
            (((v : ℝ) / V) ^ 2 - ((u : ℝ) / U) * ((v : ℝ) / V)) * (V : ℝ) ^ 2 +
            ((u : ℝ) / U) * ((v : ℝ) / V) * dist (ξ U) (η V) ^ 2 =
            (u : ℝ) ^ 2 + (v : ℝ) ^ 2 - 2 * (u : ℝ) * (v : ℝ) * γ U V := by
          dsimp [γ]; field_simp [hU.ne', hV.ne']; ring
        have h1 : dist (ξ u) (η v) ^ 2 ≤
            (u : ℝ) ^ 2 + (v : ℝ) ^ 2 - 2 * (u : ℝ) * (v : ℝ) * γ U V :=
          hcat_uv.trans_eq halg
        have h2uv : 0 < 2 * (u : ℝ) * (v : ℝ) := by positivity
        rw [show γ u v = ((u : ℝ) ^ 2 + (v : ℝ) ^ 2 - dist (ξ u) (η v) ^ 2) / (2 * (u : ℝ) * (v : ℝ))
          from rfl, le_div_iff₀ h2uv]
        linarith
      have hγ_diag : ∀ (c : NNReal), 0 < (c : ℝ) →
          Tendsto (fun n : ℕ => γ (c * (n : NNReal)) (c * (n : NNReal)))
            atTop (nhds (Real.cos (titsAngle ξ η))) := by
        intro c hc
        have hsin := tendsto_sin_half_titsAngle hcat ξ η c hc
        have hlim1 : Tendsto (fun n : ℕ =>
            1 - 2 * (dist (ξ (c * (n : NNReal))) (η (c * (n : NNReal))) /
              (2 * (c : ℝ) * (n : ℝ))) ^ 2)
            atTop (nhds (1 - 2 * Real.sin (titsAngle ξ η / 2) ^ 2)) :=
          tendsto_const_nhds.sub ((hsin.pow 2).const_mul 2)
        have hcos_eq : 1 - 2 * Real.sin (titsAngle ξ η / 2) ^ 2 = Real.cos (titsAngle ξ η) := by
          conv_rhs => rw [show titsAngle ξ η = 2 * (titsAngle ξ η / 2) by ring]
          rw [Real.cos_two_mul', Real.cos_sq']; ring
        rw [hcos_eq] at hlim1
        refine hlim1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hcoe : ((c * (n : NNReal) : NNReal) : ℝ) = (c : ℝ) * (n : ℝ) :=
          NNReal.coe_mul c (n : NNReal)
        change 1 - 2 * (dist (ξ (c * (n : NNReal))) (η (c * (n : NNReal))) /
            (2 * (c : ℝ) * (n : ℝ))) ^ 2 =
          (((c * (n : NNReal) : NNReal) : ℝ) ^ 2 + ((c * (n : NNReal) : NNReal) : ℝ) ^ 2 -
            dist (ξ (c * (n : NNReal))) (η (c * (n : NNReal))) ^ 2) /
          (2 * ((c * (n : NNReal) : NNReal) : ℝ) * ((c * (n : NNReal) : NNReal) : ℝ))
        rw [hcoe]
        field_simp [hc.ne', hnpos.ne']; ring
      let m : NNReal := min c₁ c₂
      let M : NNReal := max c₁ c₂
      have hm_pos : 0 < (m : ℝ) := lt_min hc₁pos hc₂pos
      have hM_pos : 0 < (M : ℝ) := lt_of_lt_of_le hc₁pos (le_max_left c₁ c₂)
      have hγ_lim : Tendsto (fun n : ℕ => γ (c₁ * (n : NNReal)) (c₂ * (n : NNReal)))
          atTop (nhds (Real.cos (titsAngle ξ η))) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (hγ_diag M hM_pos) (hγ_diag m hm_pos) ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          refine hγ_anti (by rw [NNReal.coe_mul]; exact mul_pos hc₁pos hnpos)
            (by rw [NNReal.coe_mul, NNReal.coe_mul]; exact mul_le_mul_of_nonneg_right (le_max_left (c₁ : ℝ) (c₂ : ℝ)) hnpos.le)
            (by rw [NNReal.coe_mul]; exact mul_pos hc₂pos hnpos)
            (by rw [NNReal.coe_mul, NNReal.coe_mul]; exact mul_le_mul_of_nonneg_right (le_max_right (c₁ : ℝ) (c₂ : ℝ)) hnpos.le)
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          refine hγ_anti (by rw [NNReal.coe_mul]; exact mul_pos hm_pos hnpos)
            (by rw [NNReal.coe_mul, NNReal.coe_mul]; exact mul_le_mul_of_nonneg_right (min_le_left (c₁ : ℝ) (c₂ : ℝ)) hnpos.le)
            (by rw [NNReal.coe_mul]; exact mul_pos hm_pos hnpos)
            (by rw [NNReal.coe_mul, NNReal.coe_mul]; exact mul_le_mul_of_nonneg_right (min_le_right (c₁ : ℝ) (c₂ : ℝ)) hnpos.le)
      have hfin := tendsto_const_nhds (x := (c₁ : ℝ) ^ 2 + (c₂ : ℝ) ^ 2) |>.sub
        (hγ_lim.const_mul (2 * (c₁ : ℝ) * (c₂ : ℝ)))
      refine hfin.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcoe1 : ((c₁ * (n : NNReal) : NNReal) : ℝ) = (c₁ : ℝ) * (n : ℝ) :=
        NNReal.coe_mul c₁ (n : NNReal)
      have hcoe2 : ((c₂ * (n : NNReal) : NNReal) : ℝ) = (c₂ : ℝ) * (n : ℝ) :=
        NNReal.coe_mul c₂ (n : NNReal)
      change ((c₁ : ℝ) ^ 2 + (c₂ : ℝ) ^ 2) - 2 * (c₁ : ℝ) * (c₂ : ℝ) *
          ((((c₁ * (n : NNReal) : NNReal) : ℝ) ^ 2 + ((c₂ * (n : NNReal) : NNReal) : ℝ) ^ 2 -
            dist (ξ (c₁ * (n : NNReal))) (η (c₂ * (n : NNReal))) ^ 2) /
          (2 * ((c₁ * (n : NNReal) : NNReal) : ℝ) * ((c₂ * (n : NNReal) : NNReal) : ℝ))) =
        dist (ξ (c₁ * (n : NNReal))) (η (c₂ * (n : NNReal))) ^ 2 / ((n : ℝ) ^ 2)
      rw [hcoe1, hcoe2]
      field_simp [hc₁pos.ne', hc₂pos.ne', hnpos.ne']; ring

/-- Lemma 2.3 `(R2)–(R3)`: A boundary-minimal proper CAT(0) space whose Tits boundary is not a
nontrivial spherical join is irreducible as a metric space (`IsIrreducibleMetric Y`). -/
lemma lemma_2_3_irreducible_of_no_join {Y : Type u} [MetricSpace Y] [ProperSpace Y] (o' : Y)
    (hcatY : IsCAT0 Y)
    (hbmY : IsBoundaryMinimal Y o')
    (hnojoinY : ¬ IsNontrivialSphericalJoin (GeodesicRay o') titsAngle) :
    IsIrreducibleMetric Y := by
  rintro ⟨Y₁, Y₂, inst₁, inst₂, hnt₁, hnt₂, Φ, hΦ⟩
  let _ : MetricSpace Y₁ := inst₁
  let _ : MetricSpace Y₂ := inst₂
  let π₁ : Y → Y₁ := fun y => (Φ.symm y).1
  let π₂ : Y → Y₂ := fun y => (Φ.symm y).2
  let p₁ : Y₁ := π₁ o'
  let p₂ : Y₂ := π₂ o'
  have hΦ_eta : ∀ y : Y, Φ (π₁ y, π₂ y) = y := fun y => Φ.apply_symm_apply y
  have hΦ_sq : ∀ p q : Y₁ × Y₂, dist (Φ p) (Φ q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
    intro p q
    rw [hΦ p q, Real.sq_sqrt (by positivity)]
  have hπ₁_lip : ∀ x y : Y, dist (π₁ x) (π₁ y) ≤ dist x y := by
    intro x y
    have hsq : dist (π₁ x) (π₁ y) ^ 2 ≤ dist x y ^ 2 := by
      have := hΦ_sq (π₁ x, π₂ x) (π₁ y, π₂ y)
      rw [hΦ_eta x, hΦ_eta y] at this
      nlinarith [sq_nonneg (dist (π₂ x) (π₂ y))]
    nlinarith [dist_nonneg (x := π₁ x) (y := π₁ y), dist_nonneg (x := x) (y := y)]
  have hπ₂_lip : ∀ x y : Y, dist (π₂ x) (π₂ y) ≤ dist x y := by
    intro x y
    have hsq : dist (π₂ x) (π₂ y) ^ 2 ≤ dist x y ^ 2 := by
      have := hΦ_sq (π₁ x, π₂ x) (π₁ y, π₂ y)
      rw [hΦ_eta x, hΦ_eta y] at this
      nlinarith [sq_nonneg (dist (π₁ x) (π₁ y))]
    nlinarith [dist_nonneg (x := π₂ x) (y := π₂ y), dist_nonneg (x := x) (y := y)]
  have hπ₁_cont : Continuous π₁ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using hπ₁_lip x y).continuous
  have hπ₂_cont : Continuous π₂ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using hπ₂_lip x y).continuous
  let S₁ : Set Y := {y : Y | π₂ y = p₂}
  let S₂ : Set Y := {y : Y | π₁ y = p₁}
  have hS₁_cl : IsClosed S₁ := isClosed_eq hπ₂_cont continuous_const
  have hS₂_cl : IsClosed S₂ := isClosed_eq hπ₁_cont continuous_const
  have hS₁_cv : IsGeodesicallyConvex S₁ := by
    intro x hx z hz γ hγ t ht
    change π₂ (γ t) = p₂
    have hx' : Φ (π₁ x, p₂) = x := by rw [← hx, hΦ_eta]
    have hz' : Φ (π₁ z, p₂) = z := by rw [← hz, hΦ_eta]
    have hxz : dist x z = dist (π₁ x) (π₁ z) := by
      have := hΦ_sq (π₁ x, p₂) (π₁ z, p₂)
      rw [hx', hz', dist_self, zero_pow two_ne_zero, add_zero] at this
      nlinarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := π₁ x) (y := π₁ z)]
    have hleft : dist (π₁ x) (π₁ (γ t)) ^ 2 + dist p₂ (π₂ (γ t)) ^ 2 =
        (t * dist (π₁ x) (π₁ z)) ^ 2 := by
      have h1 := seg_dist_left hγ ht
      have h2 := hΦ_sq (π₁ x, p₂) (π₁ (γ t), π₂ (γ t))
      rw [hx', hΦ_eta (γ t), h1, hxz] at h2
      exact h2.symm
    have hright : dist (π₁ (γ t)) (π₁ z) ^ 2 + dist (π₂ (γ t)) p₂ ^ 2 =
        ((1 - t) * dist (π₁ x) (π₁ z)) ^ 2 := by
      have h1 := seg_dist_right hγ ht
      have h2 := hΦ_sq (π₁ (γ t), π₂ (γ t)) (π₁ z, p₂)
      rw [hΦ_eta (γ t), hz', h1, hxz] at h2
      exact h2.symm
    by_contra hne
    have hpos : 0 < dist p₂ (π₂ (γ t)) := dist_pos.mpr (Ne.symm hne)
    have hpos2 : 0 < dist p₂ (π₂ (γ t)) ^ 2 := sq_pos_of_pos hpos
    have hlt1 : dist (π₁ x) (π₁ (γ t)) < t * dist (π₁ x) (π₁ z) := by
      have hnn : 0 ≤ t * dist (π₁ x) (π₁ z) := mul_nonneg ht.1 dist_nonneg
      nlinarith [dist_nonneg (x := π₁ x) (y := π₁ (γ t))]
    have hlt2 : dist (π₁ (γ t)) (π₁ z) < (1 - t) * dist (π₁ x) (π₁ z) := by
      rw [dist_comm (π₂ (γ t)) p₂] at hright
      have hnn : 0 ≤ (1 - t) * dist (π₁ x) (π₁ z) := mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg
      nlinarith [dist_nonneg (x := π₁ (γ t)) (y := π₁ z)]
    linarith [dist_triangle (π₁ x) (π₁ (γ t)) (π₁ z)]
  have hS₂_cv : IsGeodesicallyConvex S₂ := by
    intro x hx z hz γ hγ t ht
    change π₁ (γ t) = p₁
    have hx' : Φ (p₁, π₂ x) = x := by rw [← hx, hΦ_eta]
    have hz' : Φ (p₁, π₂ z) = z := by rw [← hz, hΦ_eta]
    have hxz : dist x z = dist (π₂ x) (π₂ z) := by
      have := hΦ_sq (p₁, π₂ x) (p₁, π₂ z)
      rw [hx', hz', dist_self, zero_pow two_ne_zero, zero_add] at this
      nlinarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := π₂ x) (y := π₂ z)]
    have hleft : dist p₁ (π₁ (γ t)) ^ 2 + dist (π₂ x) (π₂ (γ t)) ^ 2 =
        (t * dist (π₂ x) (π₂ z)) ^ 2 := by
      have h1 := seg_dist_left hγ ht
      have h2 := hΦ_sq (p₁, π₂ x) (π₁ (γ t), π₂ (γ t))
      rw [hx', hΦ_eta (γ t), h1, hxz] at h2
      exact h2.symm
    have hright : dist (π₁ (γ t)) p₁ ^ 2 + dist (π₂ (γ t)) (π₂ z) ^ 2 =
        ((1 - t) * dist (π₂ x) (π₂ z)) ^ 2 := by
      have h1 := seg_dist_right hγ ht
      have h2 := hΦ_sq (π₁ (γ t), π₂ (γ t)) (p₁, π₂ z)
      rw [hΦ_eta (γ t), hz', h1, hxz] at h2
      exact h2.symm
    by_contra hne
    have hpos : 0 < dist p₁ (π₁ (γ t)) := dist_pos.mpr (Ne.symm hne)
    have hpos2 : 0 < dist p₁ (π₁ (γ t)) ^ 2 := sq_pos_of_pos hpos
    have hlt1 : dist (π₂ x) (π₂ (γ t)) < t * dist (π₂ x) (π₂ z) := by
      have hnn : 0 ≤ t * dist (π₂ x) (π₂ z) := mul_nonneg ht.1 dist_nonneg
      nlinarith [dist_nonneg (x := π₂ x) (y := π₂ (γ t))]
    have hlt2 : dist (π₂ (γ t)) (π₂ z) < (1 - t) * dist (π₂ x) (π₂ z) := by
      rw [dist_comm (π₁ (γ t)) p₁] at hright
      have hnn : 0 ≤ (1 - t) * dist (π₂ x) (π₂ z) := mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg
      nlinarith [dist_nonneg (x := π₂ (γ t)) (y := π₂ z)]
    linarith [dist_triangle (π₂ x) (π₂ (γ t)) (π₂ z)]
  have hseg_Y₁ : ∀ a₁ b₁ : Y₁, ∃ γ₁ : ℝ → Y₁, IsGeodesicSegment a₁ b₁ γ₁ := by
    intro a₁ b₁
    let γ := geoSeg hcatY (Φ (a₁, p₂)) (Φ (b₁, p₂))
    have hγ := geoSeg_spec hcatY (Φ (a₁, p₂)) (Φ (b₁, p₂))
    refine ⟨fun t => π₁ (γ t), ?_, ?_, fun s hs t ht => ?_⟩
    · dsimp [γ]; rw [hγ.1]; simp [π₁]
    · dsimp [γ]; rw [hγ.2.1]; simp [π₁]
    · have hsS : π₂ (γ s) = p₂ := hS₁_cv _ (by simp [S₁, π₂]) _ (by simp [S₁, π₂]) γ hγ s hs
      have htS : π₂ (γ t) = p₂ := hS₁_cv _ (by simp [S₁, π₂]) _ (by simp [S₁, π₂]) γ hγ t ht
      have hgs : Φ (π₁ (γ s), p₂) = γ s := by rw [← hsS, hΦ_eta]
      have hgt : Φ (π₁ (γ t), p₂) = γ t := by rw [← htS, hΦ_eta]
      have h1 : dist (γ s) (γ t) = dist (π₁ (γ s)) (π₁ (γ t)) := by
        have hsq := hΦ_sq (π₁ (γ s), p₂) (π₁ (γ t), p₂)
        rw [hgs, hgt, dist_self, zero_pow two_ne_zero, add_zero] at hsq
        nlinarith [dist_nonneg (x := γ s) (y := γ t), dist_nonneg (x := π₁ (γ s)) (y := π₁ (γ t))]
      have h2 : dist (Φ (a₁, p₂)) (Φ (b₁, p₂)) = dist a₁ b₁ := by
        have hsq := hΦ_sq (a₁, p₂) (b₁, p₂)
        rw [dist_self, zero_pow two_ne_zero, add_zero] at hsq
        nlinarith [dist_nonneg (x := Φ (a₁, p₂)) (y := Φ (b₁, p₂)), dist_nonneg (x := a₁) (y := b₁)]
      dsimp
      rw [← h1, hγ.2.2 s hs t ht, h2]
  have hseg_Y₂ : ∀ a₂ b₂ : Y₂, ∃ γ₂ : ℝ → Y₂, IsGeodesicSegment a₂ b₂ γ₂ := by
    intro a₂ b₂
    let γ := geoSeg hcatY (Φ (p₁, a₂)) (Φ (p₁, b₂))
    have hγ := geoSeg_spec hcatY (Φ (p₁, a₂)) (Φ (p₁, b₂))
    refine ⟨fun t => π₂ (γ t), ?_, ?_, fun s hs t ht => ?_⟩
    · dsimp [γ]; rw [hγ.1]; simp [π₂]
    · dsimp [γ]; rw [hγ.2.1]; simp [π₂]
    · have hsS : π₁ (γ s) = p₁ := hS₂_cv _ (by simp [S₂, π₁]) _ (by simp [S₂, π₁]) γ hγ s hs
      have htS : π₁ (γ t) = p₁ := hS₂_cv _ (by simp [S₂, π₁]) _ (by simp [S₂, π₁]) γ hγ t ht
      have hgs : Φ (p₁, π₂ (γ s)) = γ s := by rw [← hsS, hΦ_eta]
      have hgt : Φ (p₁, π₂ (γ t)) = γ t := by rw [← htS, hΦ_eta]
      have h1 : dist (γ s) (γ t) = dist (π₂ (γ s)) (π₂ (γ t)) := by
        have hsq := hΦ_sq (p₁, π₂ (γ s)) (p₁, π₂ (γ t))
        rw [hgs, hgt, dist_self, zero_pow two_ne_zero, zero_add] at hsq
        nlinarith [dist_nonneg (x := γ s) (y := γ t), dist_nonneg (x := π₂ (γ s)) (y := π₂ (γ t))]
      have h2 : dist (Φ (p₁, a₂)) (Φ (p₁, b₂)) = dist a₂ b₂ := by
        have hsq := hΦ_sq (p₁, a₂) (p₁, b₂)
        rw [dist_self, zero_pow two_ne_zero, zero_add] at hsq
        nlinarith [dist_nonneg (x := Φ (p₁, a₂)) (y := Φ (p₁, b₂)), dist_nonneg (x := a₂) (y := b₂)]
      dsimp
      rw [← h1, hγ.2.2 s hs t ht, h2]
  have hray_proj_linear : ∀ (z : GeodesicRay o') (u v : NNReal),
      dist (π₁ (z u)) (π₁ (z v)) = |(u : ℝ) - (v : ℝ)| * dist p₁ (π₁ (z 1)) ∧
      dist (π₂ (z u)) (π₂ (z v)) = |(u : ℝ) - (v : ℝ)| * dist p₂ (π₂ (z 1)) := by
    intro z u v
    let R : NNReal := max (max u v) 1 + 1
    have hR_pos : (0 : ℝ) < (R : ℝ) := by
      change (0 : ℝ) < (max (max u v) 1 : NNReal) + 1; positivity
    have huR : (u : ℝ) ≤ (R : ℝ) := by
      have : u ≤ max (max u v) 1 := (le_max_left u v).trans (le_max_left _ _)
      have : (u : ℝ) ≤ (max (max u v) 1 : NNReal) := this
      change (u : ℝ) ≤ (max (max u v) 1 : NNReal) + 1
      linarith
    have hvR : (v : ℝ) ≤ (R : ℝ) := by
      have : v ≤ max (max u v) 1 := (le_max_right u v).trans (le_max_left _ _)
      have : (v : ℝ) ≤ (max (max u v) 1 : NNReal) := this
      change (v : ℝ) ≤ (max (max u v) 1 : NNReal) + 1
      linarith
    have h1R : (1 : ℝ) ≤ (R : ℝ) := by
      have : (1 : NNReal) ≤ max (max u v) 1 := le_max_right _ _
      have : (1 : ℝ) ≤ (max (max u v) 1 : NNReal) := this
      change (1 : ℝ) ≤ (max (max u v) 1 : NNReal) + 1
      linarith
    obtain ⟨γ₁, hγ₁⟩ := hseg_Y₁ p₁ (π₁ (z R))
    obtain ⟨γ₂, hγ₂⟩ := hseg_Y₂ p₂ (π₂ (z R))
    have hprod_seg : IsGeodesicSegment o' (z R) (fun t => Φ (γ₁ t, γ₂ t)) := by
      refine ⟨?_, ?_, fun s hs t ht => ?_⟩
      · dsimp; rw [hγ₁.1, hγ₂.1]; exact hΦ_eta o'
      · dsimp; rw [hγ₁.2.1, hγ₂.2.1]; exact hΦ_eta (z R)
      · dsimp
        rw [hΦ, hγ₁.2.2 s hs t ht, hγ₂.2.2 s hs t ht]
        have hsq_R := hΦ_sq (p₁, p₂) (π₁ (z R), π₂ (z R))
        rw [hΦ_eta o', hΦ_eta (z R)] at hsq_R
        have halg : (|s - t| * dist p₁ (π₁ (z R))) ^ 2 + (|s - t| * dist p₂ (π₂ (z R))) ^ 2 =
            (|s - t| * dist o' (z R)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, ← hsq_R, mul_pow]
        rw [halg, Real.sqrt_sq (mul_nonneg (abs_nonneg _) dist_nonneg)]
    have hpoint : ∀ w : NNReal, (w : ℝ) ≤ (R : ℝ) →
        π₁ (z w) = γ₁ ((w : ℝ) / R) ∧ π₂ (z w) = γ₂ ((w : ℝ) / R) := by
      intro w hw
      have ht : (w : ℝ) / R ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg w.coe_nonneg hR_pos.le, (div_le_one hR_pos).mpr hw⟩
      have heq := seg_unique hcatY (seg_of_ray z R) hprod_seg ht
      have hsub : Real.toNNReal ((w : ℝ) / (R : ℝ) * (R : ℝ)) = w := by
        rw [div_mul_cancel₀ _ hR_pos.ne', Real.toNNReal_coe]
      change z (Real.toNNReal ((w : ℝ) / (R : ℝ) * (R : ℝ))) = Φ (γ₁ ((w : ℝ) / R), γ₂ ((w : ℝ) / R)) at heq
      rw [hsub] at heq
      rw [heq]
      exact ⟨by simp [π₁], by simp [π₂]⟩
    have hu_pt := hpoint u huR
    have hv_pt := hpoint v hvR
    have h1_pt := hpoint 1 h1R
    have h1_eq1 : π₁ (z 1) = γ₁ (1 / (R : ℝ)) := by simpa using h1_pt.1
    have h1_eq2 : π₂ (z 1) = γ₂ (1 / (R : ℝ)) := by simpa using h1_pt.2
    have h1_d1 : dist p₁ (π₁ (z 1)) = (1 / (R : ℝ)) * dist p₁ (π₁ (z R)) := by
      have h := hγ₁.2.2 0 ⟨le_rfl, zero_le_one⟩ (1 / (R : ℝ))
        ⟨div_nonneg zero_le_one hR_pos.le, (div_le_one hR_pos).mpr h1R⟩
      rw [hγ₁.1, ← h1_eq1, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg zero_le_one hR_pos.le)] at h
      exact h
    have h1_d2 : dist p₂ (π₂ (z 1)) = (1 / (R : ℝ)) * dist p₂ (π₂ (z R)) := by
      have h := hγ₂.2.2 0 ⟨le_rfl, zero_le_one⟩ (1 / (R : ℝ))
        ⟨div_nonneg zero_le_one hR_pos.le, (div_le_one hR_pos).mpr h1R⟩
      rw [hγ₂.1, ← h1_eq2, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg zero_le_one hR_pos.le)] at h
      exact h
    have hu_mem : (u : ℝ) / R ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg u.coe_nonneg hR_pos.le, (div_le_one hR_pos).mpr huR⟩
    have hv_mem : (v : ℝ) / R ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg v.coe_nonneg hR_pos.le, (div_le_one hR_pos).mpr hvR⟩
    constructor
    · rw [hu_pt.1, hv_pt.1, hγ₁.2.2 _ hu_mem _ hv_mem, h1_d1, ← sub_div, abs_div,
        abs_of_pos hR_pos]
      field_simp [hR_pos.ne']
    · rw [hu_pt.2, hv_pt.2, hγ₂.2.2 _ hu_mem _ hv_mem, h1_d2, ← sub_div, abs_div,
        abs_of_pos hR_pos]
      field_simp [hR_pos.ne']
  by_cases hbdd₁ : Bornology.IsBounded (Set.univ : Set Y₁)
  · obtain ⟨B, hB⟩ := hbdd₁.subset_closedBall p₁
    have hfull₂ : HasFullBoundarySubset o' S₂ := by
      intro ξ
      refine ⟨o', ξ, fun t => ?_, 0, fun t => by simp [dist_self]⟩
      change π₁ (ξ t) = p₁
      have hc₁0 : dist p₁ (π₁ (ξ 1)) = 0 := by
        by_contra hc₁_ne
        have hc₁_pos : 0 < dist p₁ (π₁ (ξ 1)) := lt_of_le_of_ne dist_nonneg (Ne.symm hc₁_ne)
        obtain ⟨N, hN⟩ := exists_nat_gt (max 0 B / dist p₁ (π₁ (ξ 1)))
        have hlin := (hray_proj_linear ξ (N : NNReal) 0).1
        rw [ξ.map_zero', NNReal.coe_zero, NNReal.coe_natCast, sub_zero,
          abs_of_nonneg (Nat.cast_nonneg N)] at hlin
        change dist (π₁ (ξ (N : NNReal))) p₁ = (N : ℝ) * dist p₁ (π₁ (ξ 1)) at hlin
        have hle_B : dist (π₁ (ξ (N : NNReal))) p₁ ≤ max 0 B :=
          (Metric.mem_closedBall.mp (hB (Set.mem_univ _))).trans (le_max_right 0 B)
        have hmul := (div_lt_iff₀ hc₁_pos).mp hN
        linarith
      have hlin := (hray_proj_linear ξ t 0).1
      rw [ξ.map_zero', hc₁0, mul_zero] at hlin
      exact dist_le_zero.mp hlin.le
    have hS₂_univ : S₂ = Set.univ :=
      hbmY S₂ ⟨o', rfl⟩ hS₂_cl hS₂_cv hfull₂
    obtain ⟨y₁, hy₁⟩ := exists_ne p₁
    have hmem : Φ (y₁, p₂) ∈ S₂ := hS₂_univ.symm ▸ Set.mem_univ _
    have : y₁ = p₁ := by simpa [S₂, π₁] using hmem
    exact hy₁ this
  · by_cases hbdd₂ : Bornology.IsBounded (Set.univ : Set Y₂)
    · obtain ⟨B, hB⟩ := hbdd₂.subset_closedBall p₂
      have hfull₁ : HasFullBoundarySubset o' S₁ := by
        intro ξ
        refine ⟨o', ξ, fun t => ?_, 0, fun t => by simp [dist_self]⟩
        change π₂ (ξ t) = p₂
        have hc₂0 : dist p₂ (π₂ (ξ 1)) = 0 := by
          by_contra hc₂_ne
          have hc₂_pos : 0 < dist p₂ (π₂ (ξ 1)) := lt_of_le_of_ne dist_nonneg (Ne.symm hc₂_ne)
          obtain ⟨N, hN⟩ := exists_nat_gt (max 0 B / dist p₂ (π₂ (ξ 1)))
          have hlin := (hray_proj_linear ξ (N : NNReal) 0).2
          rw [ξ.map_zero', NNReal.coe_zero, NNReal.coe_natCast, sub_zero,
            abs_of_nonneg (Nat.cast_nonneg N)] at hlin
          change dist (π₂ (ξ (N : NNReal))) p₂ = (N : ℝ) * dist p₂ (π₂ (ξ 1)) at hlin
          have hle_B : dist (π₂ (ξ (N : NNReal))) p₂ ≤ max 0 B :=
            (Metric.mem_closedBall.mp (hB (Set.mem_univ _))).trans (le_max_right 0 B)
          have hmul := (div_lt_iff₀ hc₂_pos).mp hN
          linarith
        have hlin := (hray_proj_linear ξ t 0).2
        rw [ξ.map_zero', hc₂0, mul_zero] at hlin
        exact dist_le_zero.mp hlin.le
      have hS₁_univ : S₁ = Set.univ :=
        hbmY S₁ ⟨o', rfl⟩ hS₁_cl hS₁_cv hfull₁
      obtain ⟨y₂, hy₂⟩ := exists_ne p₂
      have hmem : Φ (p₁, y₂) ∈ S₁ := hS₁_univ.symm ▸ Set.mem_univ _
      have : y₂ = p₂ := by simpa [S₁, π₂] using hmem
      exact hy₂ this
    · apply hnojoinY
      let A : Set (GeodesicRay o') := {α | ∀ s : NNReal, π₂ (α s) = p₂}
      let B : Set (GeodesicRay o') := {β | ∀ s : NNReal, π₁ (β s) = p₁}
      have hA_ne : A.Nonempty := by
        have hex_a : ∀ n : ℕ, ∃ a : Y₁, (n : ℝ) < dist p₁ a := by
          intro n
          by_contra hall
          push Not at hall
          apply hbdd₁
          rw [Metric.isBounded_iff_subset_closedBall p₁]
          exact ⟨(n : ℝ), fun a _ => Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hall a)⟩
        choose a ha using hex_a
        let x : ℕ → Y := fun n => Φ (a n, p₂)
        have hinf : Tendsto (fun n : ℕ => dist o' (x n)) atTop atTop := by
          refine tendsto_atTop_atTop.mpr fun M => ?_
          obtain ⟨N, hN⟩ := exists_nat_gt M
          refine ⟨N, fun n hn => ?_⟩
          have hsq := hΦ_sq (p₁, p₂) (a n, p₂)
          rw [hΦ_eta o', dist_self, zero_pow two_ne_zero, add_zero] at hsq
          have hd : dist o' (x n) = dist p₁ (a n) := by
            nlinarith [dist_nonneg (x := o') (y := x n), dist_nonneg (x := p₁) (y := a n)]
          have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith [ha n]
        obtain ⟨φ, α, -, hlim⟩ := exists_tendstoRay_subseq hcatY hinf
        refine ⟨α, fun r => ?_⟩
        have hmem_proj : ∀ k : ℕ, rayProj hcatY o' (x (φ k)) r ∈ S₁ := by
          intro k
          have h01 : min 1 ((r : ℝ) / dist o' (x (φ k))) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_min zero_le_one (div_nonneg r.coe_nonneg dist_nonneg), min_le_left _ _⟩
          exact hS₁_cv o' rfl (x (φ k)) (by simp [S₁, x, π₂]) _ (geoSeg_spec hcatY o' (x (φ k))) _ h01
        exact hS₁_cl.mem_of_tendsto (((tendstoRay_iff_rayProj hcatY).mp hlim).2 r)
          (Eventually.of_forall hmem_proj)
      have hB_ne : B.Nonempty := by
        have hex_b : ∀ n : ℕ, ∃ b : Y₂, (n : ℝ) < dist p₂ b := by
          intro n
          by_contra hall
          push Not at hall
          apply hbdd₂
          rw [Metric.isBounded_iff_subset_closedBall p₂]
          exact ⟨(n : ℝ), fun b _ => Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hall b)⟩
        choose b hb using hex_b
        let z : ℕ → Y := fun n => Φ (p₁, b n)
        have hinf : Tendsto (fun n : ℕ => dist o' (z n)) atTop atTop := by
          refine tendsto_atTop_atTop.mpr fun M => ?_
          obtain ⟨N, hN⟩ := exists_nat_gt M
          refine ⟨N, fun n hn => ?_⟩
          have hsq := hΦ_sq (p₁, p₂) (p₁, b n)
          rw [hΦ_eta o', dist_self, zero_pow two_ne_zero, zero_add] at hsq
          have hd : dist o' (z n) = dist p₂ (b n) := by
            nlinarith [dist_nonneg (x := o') (y := z n), dist_nonneg (x := p₂) (y := b n)]
          have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith [hb n]
        obtain ⟨φ, β, -, hlim⟩ := exists_tendstoRay_subseq hcatY hinf
        refine ⟨β, fun r => ?_⟩
        have hmem_proj : ∀ k : ℕ, rayProj hcatY o' (z (φ k)) r ∈ S₂ := by
          intro k
          have h01 : min 1 ((r : ℝ) / dist o' (z (φ k))) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_min zero_le_one (div_nonneg r.coe_nonneg dist_nonneg), min_le_left _ _⟩
          exact hS₂_cv o' rfl (z (φ k)) (by simp [S₂, z, π₁]) _ (geoSeg_spec hcatY o' (z (φ k))) _ h01
        exact hS₂_cl.mem_of_tendsto (((tendstoRay_iff_rayProj hcatY).mp hlim).2 r)
          (Eventually.of_forall hmem_proj)
      have hA_dist : ∀ (a : A) (u v : NNReal),
          dist (π₁ (a.1 u)) (π₁ (a.1 v)) = |(u : ℝ) - (v : ℝ)| := by
        intro a u v
        have hsq := hΦ_sq (π₁ (a.1 u), p₂) (π₁ (a.1 v), p₂)
        have hu' : Φ (π₁ (a.1 u), p₂) = a.1 u := by rw [← a.2 u, hΦ_eta]
        have hv' : Φ (π₁ (a.1 v), p₂) = a.1 v := by rw [← a.2 v, hΦ_eta]
        rw [hu', hv', dist_self, zero_pow two_ne_zero, add_zero, a.1.dist_eq] at hsq
        nlinarith [dist_nonneg (x := π₁ (a.1 u)) (y := π₁ (a.1 v)), abs_nonneg ((u : ℝ) - (v : ℝ))]
      have hB_dist : ∀ (b : B) (u v : NNReal),
          dist (π₂ (b.1 u)) (π₂ (b.1 v)) = |(u : ℝ) - (v : ℝ)| := by
        intro b u v
        have hsq := hΦ_sq (p₁, π₂ (b.1 u)) (p₁, π₂ (b.1 v))
        have hu' : Φ (p₁, π₂ (b.1 u)) = b.1 u := by rw [← b.2 u, hΦ_eta]
        have hv' : Φ (p₁, π₂ (b.1 v)) = b.1 v := by rw [← b.2 v, hΦ_eta]
        rw [hu', hv', dist_self, zero_pow two_ne_zero, zero_add, b.1.dist_eq] at hsq
        nlinarith [dist_nonneg (x := π₂ (b.1 u)) (y := π₂ (b.1 v)), abs_nonneg ((u : ℝ) - (v : ℝ))]
      let cosNN : Set.Icc (0 : ℝ) (Real.pi / 2) → NNReal := fun t =>
        ⟨Real.cos t.1, Real.cos_nonneg_of_mem_Icc ⟨by linarith [t.2.1, Real.pi_pos], t.2.2⟩⟩
      let sinNN : Set.Icc (0 : ℝ) (Real.pi / 2) → NNReal := fun t =>
        ⟨Real.sin t.1, Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 (by linarith [t.2.2, Real.pi_pos])⟩
      have hcoe_cos : ∀ t, ((cosNN t : NNReal) : ℝ) = Real.cos t.1 := fun _ => rfl
      have hcoe_sin : ∀ t, ((sinNN t : NNReal) : ℝ) = Real.sin t.1 := fun _ => rfl
      let joinPt : A → B → Set.Icc (0 : ℝ) (Real.pi / 2) → GeodesicRay o' := fun a b t => {
        toFun := fun s => Φ (π₁ (a.1 (cosNN t * s)), π₂ (b.1 (sinNN t * s)))
        map_zero' := by simp [a.1.map_zero', b.1.map_zero', hΦ_eta]
        dist_eq := fun u v => by
          rw [hΦ, hA_dist, hB_dist, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul,
            hcoe_cos, hcoe_sin]
          have hcs : |(Real.cos t.1 * (u : ℝ)) - (Real.cos t.1 * (v : ℝ))| ^ 2 +
              |(Real.sin t.1 * (u : ℝ)) - (Real.sin t.1 * (v : ℝ))| ^ 2 = |(u : ℝ) - (v : ℝ)| ^ 2 := by
            rw [sq_abs, sq_abs, sq_abs]
            have htrig := Real.cos_sq_add_sin_sq t.1
            calc (Real.cos t.1 * (u : ℝ) - Real.cos t.1 * (v : ℝ)) ^ 2 +
                  (Real.sin t.1 * (u : ℝ) - Real.sin t.1 * (v : ℝ)) ^ 2
                = (Real.cos t.1 ^ 2 + Real.sin t.1 ^ 2) * ((u : ℝ) - (v : ℝ)) ^ 2 := by ring
              _ = ((u : ℝ) - (v : ℝ)) ^ 2 := by rw [htrig, one_mul]
          rw [hcs, Real.sqrt_sq (abs_nonneg _)]
      }
      refine ⟨A, B, hA_ne, hB_ne, fun x y => ⟨titsAngle_nonneg x y, titsAngle_le_pi x y⟩,
        joinPt, ?_, ?_, ?_, ?_⟩
      · intro a b
        ext s
        have hc0 : cosNN ⟨0, le_rfl, by linarith [Real.pi_pos]⟩ = 1 :=
          Subtype.ext (by change Real.cos 0 = 1; exact Real.cos_zero)
        have hs0 : sinNN ⟨0, le_rfl, by linarith [Real.pi_pos]⟩ = 0 :=
          Subtype.ext (by change Real.sin 0 = 0; exact Real.sin_zero)
        change Φ (π₁ (a.1 (cosNN _ * s)), π₂ (b.1 (sinNN _ * s))) = a.1 s
        rw [hc0, hs0, one_mul, zero_mul, b.1.map_zero']
        change Φ (π₁ (a.1 s), p₂) = a.1 s
        rw [← a.2 s, hΦ_eta]
      · intro a b
        ext s
        have hc1 : cosNN ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩ = 0 :=
          Subtype.ext (by change Real.cos (Real.pi / 2) = 0; exact Real.cos_pi_div_two)
        have hs1 : sinNN ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩ = 1 :=
          Subtype.ext (by change Real.sin (Real.pi / 2) = 1; exact Real.sin_pi_div_two)
        change Φ (π₁ (a.1 (cosNN _ * s)), π₂ (b.1 (sinNN _ * s))) = b.1 s
        rw [hc1, hs1, zero_mul, one_mul, a.1.map_zero']
        change Φ (p₁, π₂ (b.1 s)) = b.1 s
        rw [← b.2 s, hΦ_eta]
      · intro z
        let c₁ : ℝ := dist p₁ (π₁ (z 1))
        let c₂ : ℝ := dist p₂ (π₂ (z 1))
        have hc₁_nn : 0 ≤ c₁ := dist_nonneg
        have hc₂_nn : 0 ≤ c₂ := dist_nonneg
        have hc_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
          have h1 := hΦ_sq (p₁, p₂) (π₁ (z 1), π₂ (z 1))
          rw [hΦ_eta o', hΦ_eta (z 1), ray_dist_zero z 1, NNReal.coe_one, one_pow] at h1
          exact h1.symm
        have hc₁_le1 : c₁ ≤ 1 := by nlinarith [sq_nonneg c₂]
        let θ : ℝ := Real.arccos c₁
        have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
          ⟨Real.arccos_nonneg c₁, Real.arccos_le_pi_div_two.mpr hc₁_nn⟩
        have hcosθ : Real.cos θ = c₁ := Real.cos_arccos (by linarith) hc₁_le1
        have hsinθ : Real.sin θ = c₂ := by
          rw [Real.sin_arccos, show 1 - c₁ ^ 2 = c₂ ^ 2 by linarith, Real.sqrt_sq hc₂_nn]
        obtain ⟨a₀, ha₀⟩ := hA_ne
        obtain ⟨b₀, hb₀⟩ := hB_ne
        have hex_a : ∃ a : A, ∀ s : NNReal, π₁ (a.1 (cosNN ⟨θ, hθ_mem⟩ * s)) = π₁ (z s) := by
          rcases eq_or_lt_of_le hc₁_nn with hc₁0 | hc₁pos
          · refine ⟨⟨a₀, ha₀⟩, fun s => ?_⟩
            have hcz : cosNN ⟨θ, hθ_mem⟩ = 0 :=
              Subtype.ext (by change Real.cos θ = 0; rw [hcosθ, ← hc₁0])
            rw [hcz, zero_mul, a₀.map_zero']
            have hlin := (hray_proj_linear z s 0).1
            rw [z.map_zero', show dist p₁ (π₁ (z 1)) = 0 from hc₁0.symm, mul_zero] at hlin
            exact (dist_le_zero.mp hlin.le).symm
          · let c₁' : NNReal := ⟨c₁, hc₁_nn⟩
            let a_ray : GeodesicRay o' := {
              toFun := fun u => Φ (π₁ (z (u / c₁')), p₂)
              map_zero' := by rw [zero_div, z.map_zero']; exact hΦ_eta o'
              dist_eq := fun u v => by
                have hsq := hΦ_sq (π₁ (z (u / c₁')), p₂) (π₁ (z (v / c₁')), p₂)
                rw [dist_self, zero_pow two_ne_zero, add_zero] at hsq
                have hd : dist (Φ (π₁ (z (u / c₁')), p₂)) (Φ (π₁ (z (v / c₁')), p₂)) =
                    dist (π₁ (z (u / c₁'))) (π₁ (z (v / c₁'))) := by
                  nlinarith [dist_nonneg (x := Φ (π₁ (z (u / c₁')), p₂))
                    (y := Φ (π₁ (z (v / c₁')), p₂)),
                    dist_nonneg (x := π₁ (z (u / c₁'))) (y := π₁ (z (v / c₁')))]
                rw [hd, (hray_proj_linear z (u / c₁') (v / c₁')).1, NNReal.coe_div, NNReal.coe_div]
                change |(u : ℝ) / c₁ - (v : ℝ) / c₁| * c₁ = |(u : ℝ) - (v : ℝ)|
                rw [← sub_div, abs_div, abs_of_pos hc₁pos, div_mul_cancel₀ _ hc₁pos.ne']
            }
            have ha_mem : a_ray ∈ A := fun u => by simp [a_ray, π₂]
            refine ⟨⟨a_ray, ha_mem⟩, fun s => ?_⟩
            have hcz : cosNN ⟨θ, hθ_mem⟩ = c₁' :=
              Subtype.ext (by change Real.cos θ = c₁; exact hcosθ)
            have hc₁'_ne : c₁' ≠ 0 := by intro h; exact hc₁pos.ne' (congrArg NNReal.toReal h)
            have hmul_div : c₁' * s / c₁' = s := mul_div_cancel_left₀ s hc₁'_ne
            change π₁ (Φ (π₁ (z ((cosNN ⟨θ, hθ_mem⟩ * s) / c₁')), p₂)) = π₁ (z s)
            rw [hcz, hmul_div]
            simp [π₁]
        have hex_b : ∃ b : B, ∀ s : NNReal, π₂ (b.1 (sinNN ⟨θ, hθ_mem⟩ * s)) = π₂ (z s) := by
          rcases eq_or_lt_of_le hc₂_nn with hc₂0 | hc₂pos
          · refine ⟨⟨b₀, hb₀⟩, fun s => ?_⟩
            have hsz : sinNN ⟨θ, hθ_mem⟩ = 0 :=
              Subtype.ext (by change Real.sin θ = 0; rw [hsinθ, ← hc₂0])
            rw [hsz, zero_mul, b₀.map_zero']
            have hlin := (hray_proj_linear z s 0).2
            rw [z.map_zero', show dist p₂ (π₂ (z 1)) = 0 from hc₂0.symm, mul_zero] at hlin
            exact (dist_le_zero.mp hlin.le).symm
          · let c₂' : NNReal := ⟨c₂, hc₂_nn⟩
            let b_ray : GeodesicRay o' := {
              toFun := fun u => Φ (p₁, π₂ (z (u / c₂')))
              map_zero' := by rw [zero_div, z.map_zero']; exact hΦ_eta o'
              dist_eq := fun u v => by
                have hsq := hΦ_sq (p₁, π₂ (z (u / c₂'))) (p₁, π₂ (z (v / c₂')))
                rw [dist_self, zero_pow two_ne_zero, zero_add] at hsq
                have hd : dist (Φ (p₁, π₂ (z (u / c₂')))) (Φ (p₁, π₂ (z (v / c₂')))) =
                    dist (π₂ (z (u / c₂'))) (π₂ (z (v / c₂'))) := by
                  nlinarith [dist_nonneg (x := Φ (p₁, π₂ (z (u / c₂'))))
                    (y := Φ (p₁, π₂ (z (v / c₂')))),
                    dist_nonneg (x := π₂ (z (u / c₂'))) (y := π₂ (z (v / c₂')))]
                rw [hd, (hray_proj_linear z (u / c₂') (v / c₂')).2, NNReal.coe_div, NNReal.coe_div]
                change |(u : ℝ) / c₂ - (v : ℝ) / c₂| * c₂ = |(u : ℝ) - (v : ℝ)|
                rw [← sub_div, abs_div, abs_of_pos hc₂pos, div_mul_cancel₀ _ hc₂pos.ne']
            }
            have hb_mem : b_ray ∈ B := fun u => by simp [b_ray, π₁]
            refine ⟨⟨b_ray, hb_mem⟩, fun s => ?_⟩
            have hsz : sinNN ⟨θ, hθ_mem⟩ = c₂' :=
              Subtype.ext (by change Real.sin θ = c₂; exact hsinθ)
            have hc₂'_ne : c₂' ≠ 0 := by intro h; exact hc₂pos.ne' (congrArg NNReal.toReal h)
            have hmul_div : c₂' * s / c₂' = s := mul_div_cancel_left₀ s hc₂'_ne
            change π₂ (Φ (p₁, π₂ (z ((sinNN ⟨θ, hθ_mem⟩ * s) / c₂')))) = π₂ (z s)
            rw [hsz, hmul_div]
            simp [π₂]
        obtain ⟨a, ha⟩ := hex_a
        obtain ⟨b, hb⟩ := hex_b
        refine ⟨a, b, ⟨θ, hθ_mem⟩, ?_⟩
        ext s
        change Φ (π₁ (a.1 (cosNN ⟨θ, hθ_mem⟩ * s)), π₂ (b.1 (sinNN ⟨θ, hθ_mem⟩ * s))) = z s
        rw [ha s, hb s, hΦ_eta]
      · intro a₁ a₂ b₁ b₂ t₁ t₂
        let ξ := joinPt a₁ b₁ t₁
        let η := joinPt a₂ b₂ t₂
        have hlim_tot := tendsto_scaled_ray_dist_sq hcatY ξ η 1 1
        simp only [one_mul, NNReal.coe_one, one_pow] at hlim_tot
        have hlim_a := tendsto_scaled_ray_dist_sq hcatY a₁.1 a₂.1 (cosNN t₁) (cosNN t₂)
        have hlim_b := tendsto_scaled_ray_dist_sq hcatY b₁.1 b₂.1 (sinNN t₁) (sinNN t₂)
        have hsum_eq : ∀ n : ℕ,
            dist (ξ (n : NNReal)) (η (n : NNReal)) ^ 2 / ((n : ℝ) ^ 2) =
            dist (a₁.1 (cosNN t₁ * (n : NNReal))) (a₂.1 (cosNN t₂ * (n : NNReal))) ^ 2 / ((n : ℝ) ^ 2) +
            dist (b₁.1 (sinNN t₁ * (n : NNReal))) (b₂.1 (sinNN t₂ * (n : NNReal))) ^ 2 / ((n : ℝ) ^ 2) := by
          intro n
          have h1 := hΦ_sq
            (π₁ (a₁.1 (cosNN t₁ * (n : NNReal))), π₂ (b₁.1 (sinNN t₁ * (n : NNReal))))
            (π₁ (a₂.1 (cosNN t₂ * (n : NNReal))), π₂ (b₂.1 (sinNN t₂ * (n : NNReal))))
          have ha_eq : dist (π₁ (a₁.1 (cosNN t₁ * (n : NNReal)))) (π₁ (a₂.1 (cosNN t₂ * (n : NNReal)))) ^ 2 =
              dist (a₁.1 (cosNN t₁ * (n : NNReal))) (a₂.1 (cosNN t₂ * (n : NNReal))) ^ 2 := by
            have hsq := hΦ_sq (π₁ (a₁.1 (cosNN t₁ * (n : NNReal))), p₂)
              (π₁ (a₂.1 (cosNN t₂ * (n : NNReal))), p₂)
            have h_1 : Φ (π₁ (a₁.1 (cosNN t₁ * (n : NNReal))), p₂) = a₁.1 (cosNN t₁ * (n : NNReal)) := by
              rw [← a₁.2 _, hΦ_eta]
            have h_2 : Φ (π₁ (a₂.1 (cosNN t₂ * (n : NNReal))), p₂) = a₂.1 (cosNN t₂ * (n : NNReal)) := by
              rw [← a₂.2 _, hΦ_eta]
            rw [h_1, h_2, dist_self, zero_pow two_ne_zero, add_zero] at hsq
            exact hsq.symm
          have hb_eq : dist (π₂ (b₁.1 (sinNN t₁ * (n : NNReal)))) (π₂ (b₂.1 (sinNN t₂ * (n : NNReal)))) ^ 2 =
              dist (b₁.1 (sinNN t₁ * (n : NNReal))) (b₂.1 (sinNN t₂ * (n : NNReal))) ^ 2 := by
            have hsq := hΦ_sq (p₁, π₂ (b₁.1 (sinNN t₁ * (n : NNReal))))
              (p₁, π₂ (b₂.1 (sinNN t₂ * (n : NNReal))))
            have h_1 : Φ (p₁, π₂ (b₁.1 (sinNN t₁ * (n : NNReal)))) = b₁.1 (sinNN t₁ * (n : NNReal)) := by
              rw [← b₁.2 _, hΦ_eta]
            have h_2 : Φ (p₁, π₂ (b₂.1 (sinNN t₂ * (n : NNReal)))) = b₂.1 (sinNN t₂ * (n : NNReal)) := by
              rw [← b₂.2 _, hΦ_eta]
            rw [h_1, h_2, dist_self, zero_pow two_ne_zero, zero_add] at hsq
            exact hsq.symm
          change dist (Φ _) (Φ _) ^ 2 / ((n : ℝ) ^ 2) = _
          rw [h1, ha_eq, hb_eq, add_div]
        have hlim_rhs := hlim_a.add hlim_b
        rw [← funext hsum_eq] at hlim_rhs
        have huniq := tendsto_nhds_unique hlim_tot hlim_rhs
        rw [hcoe_cos, hcoe_cos, hcoe_sin, hcoe_sin] at huniq
        dsimp [ξ, η] at huniq
        have htrig₁ := Real.cos_sq_add_sin_sq t₁.1
        have htrig₂ := Real.cos_sq_add_sin_sq t₂.1
        linarith

end Lemma23

/-! ### Section 2.3: Tits Diameter `≤ 3π/2` and Connectedness of `∂X` (Proposition 2.4) -/

section Proposition24

lemma nonempty_geodesicRay_of_unbounded {Y : Type*} [MetricSpace Y] [ProperSpace Y] (o' : Y)
    (hcat : IsCAT0 Y) (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) :
    Nonempty (GeodesicRay o') := by
  have hex : ∀ n : ℕ, ∃ y : Y, (n : ℝ) < dist o' y := by
    intro n
    by_contra hall
    push Not at hall
    apply hunb
    rw [Metric.isBounded_iff_subset_closedBall o']
    exact ⟨(n : ℝ), fun y _ => Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hall y)⟩
  choose y hy using hex
  have hinf : Tendsto (fun n : ℕ => dist o' (y n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith [hy n]
  obtain ⟨_, ξ, -, -⟩ := exists_tendstoRay_subseq hcat hinf
  exact ⟨ξ⟩

/-- Existence of a minimal nonempty closed `G`-invariant subset `M ⊆ ∂Y` by Zorn's lemma and
compactness of `GeodesicRay o'`. -/
lemma exists_boundary_minimal_set {G Y : Type*} [Group G] [MetricSpace Y] [ProperSpace Y]
    [MulAction G Y] (o' : Y) (hcat : IsCAT0 Y)
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y)) :
    ∃ M : Set (GeodesicRay o'), IsBoundaryMinimalSet G o' M := by
  obtain ⟨ξ₀⟩ := nonempty_geodesicRay_of_unbounded o' hcat hunb
  have : CompactSpace (GeodesicRay o') := ray_compactSpace o'
  let 𝒮 : Set (Set (GeodesicRay o')) :=
    {S | S.Nonempty ∧ IsClosed S ∧ IsBoundaryInvariant G o' S}
  have huniv : (Set.univ : Set (GeodesicRay o')) ∈ 𝒮 :=
    ⟨⟨ξ₀, trivial⟩, isClosed_univ, fun _ _ _ _ _ => trivial⟩
  have hzorn := zorn_superset_nonempty 𝒮 (fun c hc𝒮 hchain hcne => by
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_⟩, fun S hS => Set.sInter_subset_of_mem hS⟩
    · have : Nonempty c := hcne.to_subtype
      have hdir : DirectedOn (· ⊇ ·) c := fun S₁ hS₁ S₂ hS₂ => by
        rcases hchain.total hS₁ hS₂ with h | h
        · exact ⟨S₁, hS₁, Set.Subset.rfl, h⟩
        · exact ⟨S₂, hS₂, h, Set.Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun S hS => (hc𝒮 hS).1) (fun S hS => (hc𝒮 hS).2.1.isCompact)
        (fun S hS => (hc𝒮 hS).2.1)
    · exact isClosed_sInter fun S hS => (hc𝒮 hS).2.1
    · intro g ξ hξ η hbdd S hS
      exact (hc𝒮 hS).2.2 g ξ (hξ S hS) η hbdd) Set.univ huniv
  rcases hzorn with ⟨M, -, ⟨hM_ne, hM_cl, hM_inv⟩, hM_min⟩
  refine ⟨M, hM_ne, hM_cl, hM_inv, fun N hNM hN_ne hN_cl hN_inv => ?_⟩
  exact Set.Subset.antisymm hNM (hM_min ⟨hN_ne, hN_cl, hN_inv⟩ hNM)

/-- In a proper CAT(0) space, any two visual boundary points `u, v` with `∠_T(u, v) < π` have an
angular midpoint `w` satisfying `∠_T(u, w) ≤ ∠_T(u, v) / 2` and `∠_T(w, v) ≤ ∠_T(u, v) / 2`. -/
lemma exists_titsAngle_midpoint {Y : Type*} [MetricSpace Y] [ProperSpace Y] (hcat : IsCAT0 Y)
    {o' : Y} {u v : GeodesicRay o'} (hlt : titsAngle u v < Real.pi) :
    ∃ w : GeodesicRay o',
      titsAngle u w ≤ titsAngle u v / 2 ∧ titsAngle w v ≤ titsAngle u v / 2 := by
  let θ : ℝ := titsAngle u v
  have hθ0 : 0 ≤ θ := titsAngle_nonneg u v
  let S : ℝ := Real.sin (θ / 2)
  have hS_lt_one : S < 1 := by
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ θ / 2) le_rfl
      (by linarith : θ / 2 < Real.pi / 2)
    rwa [Real.sin_pi_div_two] at h1
  have hL_le : ∀ n : ℕ, dist (u (n : NNReal)) (v (n : NNReal)) ≤ 2 * (n : ℝ) * S := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [u.map_zero', v.map_zero']
    · have hnpos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
      let nPos : Set.Ioi (0 : ℝ) := ⟨(n : ℝ), hnpos'⟩
      have hle : dist (u ⟨nPos.1, nPos.2.le⟩) (v ⟨nPos.1, nPos.2.le⟩) / (2 * nPos.1) ≤ S := by
        dsimp [S, θ]
        rw [sin_half_titsAngle]
        exact le_ciSup (titsAngle_ratio_bddAbove u v) nPos
      have hcoe : (⟨nPos.1, nPos.2.le⟩ : NNReal) = (n : NNReal) :=
        Subtype.ext (by change (n : ℝ) = ((n : NNReal) : ℝ); simp)
      rw [hcoe] at hle
      exact (div_le_iff₀ (by dsimp [nPos]; linarith : (0 : ℝ) < 2 * nPos.1)).mp hle |>.trans_eq
        (by dsimp [nPos]; ring)
  let m : ℕ → Y := fun n => geoSeg hcat (u (n : NNReal)) (v (n : NNReal)) (1 / 2)
  have hd_um : ∀ n : ℕ,
      dist (u (n : NNReal)) (m n) = (1 / 2) * dist (u (n : NNReal)) (v (n : NNReal)) :=
    fun n => seg_dist_left (geoSeg_spec hcat (u (n : NNReal)) (v (n : NNReal)))
      ⟨by norm_num, by norm_num⟩
  have hd_vm : ∀ n : ℕ,
      dist (v (n : NNReal)) (m n) = (1 / 2) * dist (u (n : NNReal)) (v (n : NNReal)) := by
    intro n
    rw [dist_comm]
    have h := seg_dist_right (geoSeg_spec hcat (u (n : NNReal)) (v (n : NNReal)))
      (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    dsimp [m]; linarith
  have hm_lower : ∀ n : ℕ, (1 - S) * (n : ℝ) ≤ dist o' (m n) := by
    intro n
    have hun : dist o' (u (n : NNReal)) = (n : ℝ) := by simpa using ray_dist_zero u (n : NNReal)
    have htri := dist_triangle o' (m n) (u (n : NNReal))
    rw [hun, dist_comm (m n) (u (n : NNReal)), hd_um n] at htri
    nlinarith [hL_le n]
  have hinf : Tendsto (fun n : ℕ => dist o' (m n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    have h1S : 0 < 1 - S := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (B / (1 - S))
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hmul := (div_lt_iff₀ h1S).mp (hN.trans_le hn')
    linarith [hm_lower n]
  obtain ⟨φ, w, hφ, hlim⟩ := exists_tendstoRay_subseq hcat hinf
  have hhalf_bound : ∀ z : GeodesicRay o',
      (∀ n : ℕ, dist (z (n : NNReal)) (m n) = (1 / 2) * dist (u (n : NNReal)) (v (n : NNReal))) →
      titsAngle z w ≤ θ / 2 := by
    intro z hzm
    have hsin_nn : 0 ≤ Real.sin (θ / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hratio : ∀ r : Set.Ioi (0 : ℝ),
        dist (z ⟨r.1, r.2.le⟩) (w ⟨r.1, r.2.le⟩) / (2 * r.1) ≤ Real.sin (θ / 4) := by
      intro r
      have hrpos : 0 < r.1 := r.2
      let r' : NNReal := ⟨r.1, hrpos.le⟩
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * r.1)]
      have hw_lim := ((tendstoRay_iff_rayProj hcat).mp hlim).2 r'
      have hsq_lim : Tendsto (fun k : ℕ => dist (z r') (rayProj hcat o' (m (φ k)) r') ^ 2)
          atTop (nhds (dist (z r') (w r') ^ 2)) :=
        (tendsto_const_nhds.dist hw_lim).pow 2
      have hsq_le : dist (z r') (w r') ^ 2 ≤ (Real.sin (θ / 4) * (2 * r.1)) ^ 2 := by
        refine le_of_tendsto hsq_lim ?_
        filter_upwards [(tendsto_atTop.mp hφ.tendsto_atTop) (Nat.ceil r.1 + 1),
          (tendsto_atTop.mp ((tendstoRay_iff_rayProj hcat).mp hlim).1) (r.1 + 1)] with k hk_φ hk_b
        let n : ℕ := φ k
        let b : ℝ := dist o' (m n)
        have hr_n : r.1 ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk_φ)
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hrpos hr_n
        have hr_b : r.1 ≤ b := by
          have : r.1 + 1 ≤ b := hk_b
          linarith
        have hb_pos : 0 < b := lt_of_lt_of_le hrpos hr_b
        have hcat_mid := hcat.2 o' (z (n : NNReal)) (m n)
          (fun t => z (Real.toNNReal (t * ((n : NNReal) : ℝ))))
          (geoSeg hcat o' (m n))
          (seg_of_ray z (n : NNReal)) (geoSeg_spec hcat o' (m n))
          (r.1 / (n : ℝ)) ⟨div_nonneg hrpos.le hn_pos.le, (div_le_one hn_pos).mpr hr_n⟩
          (r.1 / b) ⟨div_nonneg hrpos.le hb_pos.le, (div_le_one hb_pos).mpr hr_b⟩
        have hsub_r : Real.toNNReal ((r.1 / (n : ℝ)) * ((n : NNReal) : ℝ)) = r' := by
          ext; simp [r', div_mul_cancel₀ _ hn_pos.ne', hrpos.le]
          rfl
        have hmin_b : min 1 ((r' : ℝ) / b) = r.1 / b :=
          min_eq_right ((div_le_one hb_pos).mpr hr_b)
        have hzn : dist o' (z (n : NNReal)) = (n : ℝ) := by simpa using ray_dist_zero z (n : NNReal)
        change dist (z (Real.toNNReal ((r.1 / (n : ℝ)) * ((n : NNReal) : ℝ))))
            (geoSeg hcat o' (m n) (r.1 / b)) ^ 2 ≤ _ at hcat_mid
        rw [hsub_r, hzn, hzm n] at hcat_mid
        have hproj_eq : geoSeg hcat o' (m n) (r.1 / b) = rayProj hcat o' (m n) r' := by
          rw [rayProj, show dist o' (m n) = b from rfl, hmin_b]
        rw [hproj_eq] at hcat_mid
        let L : ℝ := dist (u (n : NNReal)) (v (n : NNReal))
        have hhalf_L_sq : ((1 / 2) * L) ^ 2 ≤ (n : ℝ) ^ 2 * (1 - Real.cos (θ / 2) ^ 2) := by
          have h1 : (1 / 2) * L ≤ (n : ℝ) * S := by linarith [hL_le n]
          have h2 : ((1 / 2) * L) ^ 2 ≤ ((n : ℝ) * S) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 : ((n : ℝ) * S) ^ 2 = (n : ℝ) ^ 2 * (1 - Real.cos (θ / 2) ^ 2) := by
            dsimp [S]; rw [mul_pow, Real.sin_sq]
          exact h2.trans_eq h3
        have hamgm : 2 * (n : ℝ) * b * Real.cos (θ / 2) ≤
            (n : ℝ) ^ 2 + b ^ 2 - ((1 / 2) * L) ^ 2 := by
          nlinarith [hhalf_L_sq, sq_nonneg ((n : ℝ) * Real.cos (θ / 2) - b)]
        have hdiv_ge : 2 * Real.cos (θ / 2) ≤
            ((n : ℝ) ^ 2 + b ^ 2 - ((1 / 2) * L) ^ 2) / ((n : ℝ) * b) := by
          rw [le_div_iff₀ (mul_pos hn_pos hb_pos)]
          linarith
        have halg : ((r.1 / (n : ℝ)) ^ 2 - (r.1 / (n : ℝ)) * (r.1 / b)) * (n : ℝ) ^ 2 +
            ((r.1 / b) ^ 2 - (r.1 / (n : ℝ)) * (r.1 / b)) * b ^ 2 +
            (r.1 / (n : ℝ)) * (r.1 / b) * ((1 / 2) * L) ^ 2 =
            r.1 ^ 2 * (2 - ((n : ℝ) ^ 2 + b ^ 2 - ((1 / 2) * L) ^ 2) / ((n : ℝ) * b)) := by
          field_simp [hn_pos.ne', hb_pos.ne']; ring
        have htrig : r.1 ^ 2 * (2 - 2 * Real.cos (θ / 2)) = (Real.sin (θ / 4) * (2 * r.1)) ^ 2 := by
          have : θ / 2 = 2 * (θ / 4) := by ring
          rw [this, Real.cos_two_mul', Real.cos_sq']; ring
        calc dist (z r') (rayProj hcat o' (m n) r') ^ 2
            ≤ r.1 ^ 2 * (2 - ((n : ℝ) ^ 2 + b ^ 2 - ((1 / 2) * L) ^ 2) / ((n : ℝ) * b)) :=
              hcat_mid.trans_eq halg
          _ ≤ r.1 ^ 2 * (2 - 2 * Real.cos (θ / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r.1)
          _ = (Real.sin (θ / 4) * (2 * r.1)) ^ 2 := htrig
      have hrhs_nn : 0 ≤ Real.sin (θ / 4) * (2 * r.1) := by positivity
      nlinarith [dist_nonneg (x := z r') (y := w r')]
    have hsup : (⨆ r : Set.Ioi (0 : ℝ),
        dist (z ⟨r.1, r.2.le⟩) (w ⟨r.1, r.2.le⟩) / (2 * r.1)) ≤ Real.sin (θ / 4) :=
      ciSup_le hratio
    unfold titsAngle
    have harc := Real.arcsin_le_arcsin hsup
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [hlt, Real.pi_pos])] at harc
    linarith
  exact ⟨w, hhalf_bound u hd_um, titsAngle_symm w v ▸ hhalf_bound v hd_vm⟩

/-- Bisection connectedness principle: in a proper CAT(0) space, any clopen subset `U ⊆ ∂Y`
containing `u` also contains every `v` with `∠_T(u, v) < π`. -/
lemma mem_clopen_of_titsAngle_lt_pi {Y : Type*} [MetricSpace Y] [ProperSpace Y] (hcat : IsCAT0 Y)
    {o' : Y} {U : Set (GeodesicRay o')} (hU : IsClopen U)
    {u v : GeodesicRay o'} (hlt : titsAngle u v < Real.pi) (hu : u ∈ U) :
    v ∈ U := by
  classical
  by_contra hv
  have : CompactSpace (GeodesicRay o') := ray_compactSpace o'
  have : FirstCountableTopology (GeodesicRay o') := ray_firstCountable hcat o'
  let step : GeodesicRay o' × GeodesicRay o' → GeodesicRay o' × GeodesicRay o' := fun p =>
    if h : titsAngle p.1 p.2 < Real.pi then
      let w := Classical.choose (exists_titsAngle_midpoint hcat h)
      if w ∈ U then (w, p.2) else (p.1, w)
    else p
  let seq : ℕ → GeodesicRay o' × GeodesicRay o' := fun k => step^[k] (u, v)
  have hseq_inv : ∀ k : ℕ,
      (seq k).1 ∈ U ∧ (seq k).2 ∉ U ∧
      titsAngle (seq k).1 (seq k).2 ≤ titsAngle u v / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      dsimp [seq]
      exact ⟨hu, hv, by simp⟩
    | succ k ih =>
      rcases ih with ⟨h1, h2, h3⟩
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hdiv_le : titsAngle u v / (2 : ℝ) ^ k ≤ titsAngle u v :=
        div_le_self (titsAngle_nonneg u v) hpow_ge
      have hlt_k : titsAngle (seq k).1 (seq k).2 < Real.pi := h3.trans_lt (hdiv_le.trans_lt hlt)
      have hstep_eq : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k (u, v)
      rw [hstep_eq]
      dsimp [step]
      simp only [hlt_k, ↓reduceDIte]
      have hw := Classical.choose_spec (exists_titsAngle_midpoint hcat hlt_k)
      by_cases hwU : Classical.choose (exists_titsAngle_midpoint hcat hlt_k) ∈ U
      · simp only [hwU, ↓reduceIte]
        refine ⟨trivial, h2, ?_⟩
        calc titsAngle (Classical.choose (exists_titsAngle_midpoint hcat hlt_k)) (seq k).2
            ≤ titsAngle (seq k).1 (seq k).2 / 2 := hw.2
          _ ≤ (titsAngle u v / (2 : ℝ) ^ k) / 2 := by linarith
          _ = titsAngle u v / (2 : ℝ) ^ (k + 1) := by rw [pow_succ, div_div]
      · simp only [hwU, ↓reduceIte]
        refine ⟨h1, not_false, ?_⟩
        calc titsAngle (seq k).1 (Classical.choose (exists_titsAngle_midpoint hcat hlt_k))
            ≤ titsAngle (seq k).1 (seq k).2 / 2 := hw.1
          _ ≤ (titsAngle u v / (2 : ℝ) ^ k) / 2 := by linarith
          _ = titsAngle u v / (2 : ℝ) ^ (k + 1) := by rw [pow_succ, div_div]
  obtain ⟨u_lim, hu_lim_U, φ, hφ, hu_conv⟩ :=
    hU.1.isCompact.tendsto_subseq (x := fun k => (seq k).1) (fun k => (hseq_inv k).1)
  obtain ⟨v_lim, hv_lim_compl, ψ, hψ, hv_conv⟩ :=
    hU.compl.1.isCompact.tendsto_subseq (x := fun k => (seq (φ k)).2)
      (fun k => (hseq_inv (φ k)).2.1)
  have hu_sub : Tendsto (fun k => (seq (φ (ψ k))).1) atTop (nhds u_lim) :=
    hu_conv.comp hψ.tendsto_atTop
  have hang_le : ∀ N : ℕ, titsAngle u_lim v_lim ≤ titsAngle u v / (2 : ℝ) ^ N := by
    intro N
    refine titsAngle_le_of_tendsto
      (hu_sub.comp (tendsto_add_atTop_nat N))
      (hv_conv.comp (tendsto_add_atTop_nat N))
      (fun k => ?_)
    have hidx_ge : N ≤ φ (ψ (k + N)) :=
      (Nat.le_add_left N k).trans ((hψ.id_le _).trans (hφ.id_le _))
    have hpow_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (φ (ψ (k + N))) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hidx_ge
    exact (hseq_inv (φ (ψ (k + N)))).2.2.trans
      (div_le_div_of_nonneg_left (titsAngle_nonneg u v) (by positivity) hpow_le)
  have hzero_lim : Tendsto (fun N : ℕ => titsAngle u v / (2 : ℝ) ^ N) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hang0 : titsAngle u_lim v_lim = 0 :=
    le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hzero_lim (Eventually.of_forall hang_le))
      (titsAngle_nonneg u_lim v_lim)
  have heq : u_lim = v_lim := (titsAngle_eq_zero_iff u_lim v_lim).mp hang0
  exact hv_lim_compl (heq ▸ hu_lim_U)

/-- Proposition 2.4: Under `(R0)–(R3)` and absence of rank-one isometries, the visual boundary
`GeodesicRay o'` satisfies `TitsDiameterLeThreePiHalves o'` (`diam_T(∂Y) ≤ 3π/2`) and is
connected (`ConnectedSpace (GeodesicRay o')`). -/
theorem proposition_2_4_diam_and_connected {Y : Type u} [MetricSpace Y] [ProperSpace Y] (o' : Y)
    (hcatY : IsCAT0 Y) (hunbY : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hirrY : IsIrreducibleMetric Y)
    {H : Type u} [Group H] [MulAction H Y]
    (hcocY : IsCocompactAction H Y) (hminY : IsMinimalAction H Y)
    (hnofixY : ¬ FixesBoundaryPoint H o')
    (hnorank1Y : ¬ ∃ h : H, IsRankOneIsometry Y h)
    (hpub : BoundaryPublishedInputs.{u}) :
    TitsDiameterLeThreePiHalves o' ∧ ConnectedSpace (GeodesicRay o') := by
  have hne_ray : Nonempty (GeodesicRay o') := nonempty_geodesicRay_of_unbounded o' hcatY hunbY
  obtain ⟨M, hM_ne, hM_cl, hM_inv, hM_min⟩ := exists_boundary_minimal_set (G := H) o' hcatY hunbY
  obtain ⟨ε, hε, hricks⟩ :=
    hpub.ricks_circumradius o' hcatY hirrY hcocY hminY hnofixY M hM_ne hM_cl hM_inv
  have hstep1 : ∀ x : GeodesicRay o', ∃ m' ∈ M, titsAngle x m' < Real.pi / 2 := by
    intro x
    obtain ⟨y, hy_dual⟩ := lemma_2_1_dual_nonempty hcatY hcocY o' x
    obtain ⟨m, hmM, hym⟩ := hricks y
    obtain ⟨m', hm'M, hsum⟩ :=
      lemma_2_1_radius hcatY hcocY.1 hM_cl hM_inv (lemma_2_1_dual_symm hy_dual) hmM
    exact ⟨m', hm'M, by linarith⟩
  have hstep2 : ∀ (x : GeodesicRay o'), ∀ m ∈ M,
      titsAngle x m < Real.pi ∨
      ∃ z : GeodesicRay o', titsAngle x z ≤ Real.pi / 2 ∧ titsAngle z m ≤ Real.pi / 2 := by
    intro x m hmM
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hge_pi, hnomid⟩
    have hang_pi : titsAngle x m = Real.pi := le_antisymm (titsAngle_le_pi x m) hge_pi
    have hdual_sub : GDualSet H o' x ⊆ M := by
      intro y hy
      obtain ⟨q, hqM, hsum⟩ := lemma_2_1_radius hcatY hcocY.1 hM_cl hM_inv hy hmM
      have h0 : titsAngle y q = 0 :=
        le_antisymm (by linarith) (titsAngle_nonneg y q)
      rwa [(titsAngle_eq_zero_iff y q).mp h0]
    have hdual_eq : GDualSet H o' x = M :=
      hM_min (GDualSet H o' x) hdual_sub
        (lemma_2_1_dual_nonempty hcatY hcocY o' x)
        (lemma_2_1_dual_closed hcatY o' x)
        (lemma_2_1_dual_inv hcatY hcocY.1 o' x)
    have hxm_dual : IsGDual H o' x m := by
      change m ∈ GDualSet H o' x; rwa [hdual_eq]
    obtain ⟨c, hc_r1, hc_end⟩ :=
      hpub.rank_one_line_of_no_tits_midpoint o' hcatY x m hang_pi
        (fun ⟨z, hz1, hz2⟩ => absurd hz2 (not_le.mpr (hnomid z hz1)))
    exact hnorank1Y (lemma_2_2_closing o' hcatY hcocY.1 hpub hc_r1 hc_end hxm_dual)
  refine ⟨?_, ?_⟩
  · -- Part 1: `TitsDiameterLeThreePiHalves o'`.
    intro x y
    obtain ⟨m, hmM, hxm⟩ := hstep1 x
    rcases hstep2 y m hmM with hlt | ⟨z, hyz, hzm⟩
    · obtain ⟨z, hyz, hzm⟩ := exists_titsAngle_midpoint hcatY hlt
      exact ⟨m, z, hxm.le, titsAngle_symm z m ▸ (hzm.trans (by linarith)),
        titsAngle_symm y z ▸ (hyz.trans (by linarith))⟩
    · exact ⟨m, z, hxm.le, titsAngle_symm z m ▸ hzm, titsAngle_symm y z ▸ hyz⟩
  · -- Part 2: `ConnectedSpace (GeodesicRay o')`.
    rw [connectedSpace_iff_clopen]
    refine ⟨hne_ray, fun U hU => ?_⟩
    by_cases hU_empty : U = ∅
    · exact Or.inl hU_empty
    · refine Or.inr (Set.eq_univ_of_forall fun x => ?_)
      obtain ⟨x₀, hx₀U⟩ := Set.nonempty_iff_ne_empty.mpr hU_empty
      obtain ⟨m₀, hm₀M, hxm₀⟩ := hstep1 x₀
      have hm₀U : m₀ ∈ U :=
        mem_clopen_of_titsAngle_lt_pi hcatY hU (hxm₀.trans (by linarith [Real.pi_pos])) hx₀U
      rcases hstep2 x m₀ hm₀M with hlt | ⟨z, hxz, hzm₀⟩
      · exact mem_clopen_of_titsAngle_lt_pi hcatY hU (titsAngle_symm x m₀ ▸ hlt) hm₀U
      · have hzU : z ∈ U :=
          mem_clopen_of_titsAngle_lt_pi hcatY hU
            ((titsAngle_symm z m₀ ▸ hzm₀).trans_lt (by linarith [Real.pi_pos])) hm₀U
        exact mem_clopen_of_titsAngle_lt_pi hcatY hU
          ((titsAngle_symm x z ▸ hxz).trans_lt (by linarith [Real.pi_pos])) hzU

/-- Corollary: `ConnectedSpace (GeodesicRay o')` under Proposition 2.4 hypotheses. -/
theorem proposition_2_4_connected {Y : Type u} [MetricSpace Y] [ProperSpace Y] (o' : Y)
    (hcatY : IsCAT0 Y) (hunbY : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hirrY : IsIrreducibleMetric Y)
    {H : Type u} [Group H] [MulAction H Y]
    (hcocY : IsCocompactAction H Y) (hminY : IsMinimalAction H Y)
    (hnofixY : ¬ FixesBoundaryPoint H o')
    (hnorank1Y : ¬ ∃ h : H, IsRankOneIsometry Y h)
    (hpub : BoundaryPublishedInputs.{u}) :
    ConnectedSpace (GeodesicRay o') :=
  (proposition_2_4_diam_and_connected o' hcatY hunbY hirrY hcocY hminY hnofixY hnorank1Y hpub).2

/-- Under `(R1)–(R3)` (unbounded, irreducible, cocompact, no rank-one isometry), `Y` is not
isometric to any Euclidean space `ℝ^m`. -/
private lemma not_euclidean_of_unbounded_irr_norank1 {Y : Type u} [MetricSpace Y]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hirr : IsIrreducibleMetric Y)
    {H : Type u} [Group H] [MulAction H Y]
    (hcoc : IsCocompactAction H Y)
    (hnorank1 : ¬ ∃ h : H, IsRankOneIsometry Y h) :
    ¬ ∃ m : ℕ, Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin m)) := by
  rintro ⟨m, ⟨e⟩⟩
  match m with
  | 0 =>
    apply hunb
    rw [Metric.isBounded_iff]
    refine ⟨0, fun x _ y _ => ?_⟩
    rw [← e.dist_eq, Subsingleton.elim (e x) (e y), dist_self]
  | 1 =>
    let eR : Y ≃ᵢ ℝ := e.trans
      { toFun := fun v => v 0
        invFun := fun r => EuclideanSpace.single 0 r
        left_inv := fun v => by ext i; fin_cases i; simp
        right_inv := fun r => by simp
        isometry_toFun := Isometry.of_dist_eq fun u v => by
          rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs] }
    have hact_real : ∀ h : H, ∃ (ε : ℝ) (c : ℝ), (ε = 1 ∨ ε = -1) ∧
        ∀ t : ℝ, eR (h • eR.symm t) = ε * t + c := by
      intro h
      let f : ℝ → ℝ := fun t => eR (h • eR.symm t)
      have hf_iso : ∀ s t : ℝ, |f s - f t| = |s - t| := fun s t => by
        rw [← Real.dist_eq, ← Real.dist_eq]
        dsimp [f]
        rw [eR.dist_eq, (hcoc.1 h).dist_eq, eR.symm.dist_eq]
      have h1 : |f 1 - f 0| = 1 := by simpa using hf_iso 1 0
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg
      · refine ⟨1, f 0, Or.inl rfl, fun t => ?_⟩
        have h0 := hf_iso t 0
        have ht1 := hf_iso t 1
        simp only [sub_zero] at h0
        have hsq0 : (f t - f 0) ^ 2 = t ^ 2 := by rw [← sq_abs, h0, sq_abs]
        have hsq1 : (f t - f 1) ^ 2 = (t - 1) ^ 2 := by rw [← sq_abs, ht1, sq_abs]
        have : f 1 = f 0 + 1 := by linarith
        nlinarith
      · refine ⟨-1, f 0, Or.inr rfl, fun t => ?_⟩
        have h0 := hf_iso t 0
        have ht1 := hf_iso t 1
        simp only [sub_zero] at h0
        have hsq0 : (f t - f 0) ^ 2 = t ^ 2 := by rw [← sq_abs, h0, sq_abs]
        have hsq1 : (f t - f 1) ^ 2 = (t - 1) ^ 2 := by rw [← sq_abs, ht1, sq_abs]
        have : f 1 = f 0 - 1 := by linarith
        nlinarith
    obtain ⟨K, hK_comp, hK_cov⟩ := hcoc.2
    obtain ⟨R, hR⟩ := (hK_comp.image eR.continuous).isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨h₁, k₁, hk₁, hh₁⟩ := hK_cov (eR.symm (max R 0 + 2))
    obtain ⟨h₂, k₂, hk₂, hh₂⟩ := hK_cov (eR.symm (3 * (max R 0) + 10))
    have hmoved : ∀ (h : H) (k : Y) (M : ℝ), k ∈ K → h • k = eR.symm M →
        |eR (h • eR.symm 0) - M| ≤ max R 0 := by
      intro h k M hk hhk
      have hk_bd : |eR k| ≤ max R 0 := by
        have hm := Metric.mem_closedBall.mp (hR ⟨k, hk, rfl⟩)
        rw [Real.dist_eq, sub_zero] at hm
        exact hm.trans (le_max_left R 0)
      have hdist : |eR (h • eR.symm 0) - M| = |eR k| := by
        rw [← Real.dist_eq, ← eR.apply_symm_apply M, ← hhk, eR.dist_eq,
          (hcoc.1 h).dist_eq, ← eR.dist_eq, eR.apply_symm_apply, Real.dist_eq, zero_sub, abs_neg]
      linarith
    have hm1 := hmoved h₁ k₁ (max R 0 + 2) hk₁ hh₁
    have hm2 := hmoved h₂ k₂ (3 * max R 0 + 10) hk₂ hh₂
    have h0_ne1 : eR (h₁ • eR.symm 0) ≠ 0 := by
      rcases abs_le.mp hm1 with ⟨hl, _⟩; linarith [le_max_right R 0]
    have h1_ne2 : eR (h₁ • eR.symm 0) ≠ eR (h₂ • eR.symm 0) := by
      rcases abs_le.mp hm1 with ⟨_, hr1⟩
      rcases abs_le.mp hm2 with ⟨hl2, _⟩
      linarith [le_max_right R 0]
    have hex_trans : ∃ (g : H) (s : ℝ), s ≠ 0 ∧ ∀ t : ℝ, eR (g • eR.symm t) = t + s := by
      obtain ⟨ε₁, c₁, hε₁, hf₁⟩ := hact_real h₁
      obtain ⟨ε₂, c₂, hε₂, hf₂⟩ := hact_real h₂
      have hc₁ : c₁ = eR (h₁ • eR.symm 0) := by simpa using (hf₁ 0).symm
      have hc₂ : c₂ = eR (h₂ • eR.symm 0) := by simpa using (hf₂ 0).symm
      rcases hε₁ with rfl | rfl
      · exact ⟨h₁, c₁, hc₁ ▸ h0_ne1, fun t => by simpa using hf₁ t⟩
      · rcases hε₂ with rfl | rfl
        · refine ⟨h₂, c₂, ?_, fun t => by simpa using hf₂ t⟩
          rcases abs_le.mp hm2 with ⟨hl2, _⟩; linarith [le_max_right R 0, hc₂]
        · refine ⟨h₂ * h₁, c₂ - c₁, sub_ne_zero.mpr (by rw [hc₁, hc₂]; exact h1_ne2.symm), fun t => ?_⟩
          rw [mul_smul, ← eR.symm_apply_apply (h₁ • eR.symm t), hf₂, hf₁]
          ring
    obtain ⟨g, s, hs_ne, hg_tr⟩ := hex_trans
    have hex_pos : ∃ (g' : H) (s' : ℝ), 0 < s' ∧ ∀ t : ℝ, eR (g' • eR.symm t) = t + s' := by
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · refine ⟨g⁻¹, -s, neg_pos.mpr hs_neg, fun t => ?_⟩
        have h1 := hg_tr (eR (g⁻¹ • eR.symm t))
        rw [eR.symm_apply_apply, smul_inv_smul, eR.apply_symm_apply] at h1
        linarith
      · exact ⟨g, s, hs_pos, hg_tr⟩
    obtain ⟨g', s', hs'_pos, hg'_tr⟩ := hex_pos
    apply hnorank1
    refine ⟨g', fun t => eR.symm t, ⟨fun a b => by rw [eR.symm.dist_eq, Real.dist_eq], ?_⟩,
      s', hs'_pos, fun t => by rw [← eR.symm_apply_apply (g' • eR.symm t), hg'_tr t]⟩
    rintro ⟨f, hf_dist, hf_zero⟩
    have h0 : |eR (f (0, 1))| = 1 := by
      have := hf_dist (0, 1) (0, 0)
      rw [hf_zero 0, ← eR.dist_eq, eR.apply_symm_apply, Real.dist_eq, sub_zero] at this
      simpa using this
    have h1 : |eR (f (0, 1)) - 1| = Real.sqrt 2 := by
      have := hf_dist (0, 1) (1, 0)
      rw [hf_zero 1, ← eR.dist_eq, eR.apply_symm_apply, Real.dist_eq] at this
      norm_num at this; exact this
    have hm : |eR (f (0, 1)) - (-1)| = Real.sqrt 2 := by
      have := hf_dist (0, 1) (-1, 0)
      rw [hf_zero (-1), ← eR.dist_eq, eR.apply_symm_apply, Real.dist_eq] at this
      have h2 : ((0 : ℝ) - -1) ^ 2 + (((1 : NNReal) : ℝ) - ((0 : NNReal) : ℝ)) ^ 2 = 2 := by
        norm_num
      rw [h2] at this
      exact this
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h0 with hp | hn
    · rw [hp] at h1; norm_num at h1; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    · rw [hn] at hm; norm_num at hm; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  | k + 2 =>
    apply hirr
    let Y₁ : Type u := ULift.{u} ℝ
    let Y₂ : Type u := ULift.{u} (EuclideanSpace ℝ (Fin (k + 1)))
    have hnt₁ : Nontrivial Y₁ :=
      ⟨⟨ULift.up 0, ULift.up 1, fun h => by
        have := congrArg ULift.down h; norm_num at this⟩⟩
    have hnt₂ : Nontrivial Y₂ :=
      ⟨⟨ULift.up 0, ULift.up (EuclideanSpace.single 0 1), fun h => by
        have := congrArg (fun z : Y₂ => z.down 0) h
        simp at this⟩⟩
    let ΦE : Y₁ × Y₂ ≃ EuclideanSpace ℝ (Fin (k + 2)) :=
      { toFun := fun p => WithLp.toLp 2 (Fin.cons p.1.down p.2.down.ofLp)
        invFun := fun v => (ULift.up (v 0), ULift.up (WithLp.toLp 2 (fun i => v i.succ)))
        left_inv := fun ⟨⟨x⟩, ⟨y⟩⟩ => by
          apply Prod.ext
          · rfl
          · apply ULift.ext; ext i; simp
        right_inv := fun v => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    refine ⟨Y₁, Y₂, inferInstance, inferInstance, hnt₁, hnt₂, ΦE.trans e.symm.toEquiv, fun p q => ?_⟩
    simp only [Equiv.trans_apply, IsometryEquiv.coe_toEquiv]
    rw [e.symm.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
    congr 1
    simp only [ΦE, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    have h1 : dist p.1 q.1 ^ 2 = dist p.1.down q.1.down ^ 2 := rfl
    have h2 : dist p.2 q.2 ^ 2 = ∑ i : Fin (k + 1), dist (p.2.down.ofLp i) (q.2.down.ofLp i) ^ 2 := by
      change dist p.2.down q.2.down ^ 2 = _
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [h1, h2]

end Proposition24

/-! ### Section 2.4: Assembly of Theorem 1.4 -/

/-- Theorem 1.4: Boundary alternative without discreteness. -/
theorem theorem_1_4_proof {X : Type u} [MetricSpace X] [ProperSpace X] (o : X)
    (hcat : IsCAT0 X) (hunb : ¬ Bornology.IsBounded (Set.univ : Set X))
    {G : Type u} [Group G] [MulAction G X]
    (hcoc : IsCocompactAction G X)
    (hnofix : ¬ FixesBoundaryPoint G o)
    (hnorank1 : ¬ ∃ g : G, IsRankOneIsometry X g)
    (hpub : BoundaryPublishedInputs.{u})
    (hcls : CLS26NonDiscreteCore.{u}) :
    IsNontrivialSphericalJoin (GeodesicRay o) titsAngle ∨
      IsThickIrreducibleSphericalBuilding (GeodesicRay o) titsAngle := by
  -- Step (R0): Pass to a countable dense subgroup `H ≤ G`.
  obtain ⟨H, hH_cnt, hcocH, hnofixH, hnorank1H⟩ :=
    lemma_2_3_countable_dense o hcat hcoc hnofix hnorank1
  have : Countable H := hH_cnt
  -- Step (R1): Pass to a minimal closed convex `H`-invariant subset `Y ⊆ X`.
  obtain ⟨Y, instMY, instPY, o', actHY, E,
      hcatY, hunbY, hcocY, hminY, hnofixY, hnorank1Y, hE_angle⟩ :=
    lemma_2_3_minimal_subset o hcat hunb hcocH hnofixH hnorank1H
  let _ : MetricSpace Y := instMY
  have : ProperSpace Y := instPY
  let _ : MulAction H Y := actHY
  -- Step (R2)–(R3): If `∂Y` is already a nontrivial spherical join, transfer to `∂X`.
  by_cases hjoinY : IsNontrivialSphericalJoin (GeodesicRay o') titsAngle
  · exact Or.inl (isNontrivialSphericalJoin_of_equiv E hE_angle hjoinY)
  · have hbmY : IsBoundaryMinimal Y o' :=
      hpub.boundary_minimal_of_minimal_cocompact o' hcatY hcocY hminY
    have hirrY : IsIrreducibleMetric Y :=
      lemma_2_3_irreducible_of_no_join o' hcatY hbmY hjoinY
    have hnonEuclY : ¬ ∃ m : ℕ, Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin m)) :=
      not_euclidean_of_unbounded_irr_norank1 hunbY hirrY hcocY hnorank1Y
    obtain ⟨hdiamY, hconnY⟩ :=
      proposition_2_4_diam_and_connected o' hcatY hunbY hirrY hcocY hminY hnofixY hnorank1Y hpub
    have : ConnectedSpace (GeodesicRay o') := hconnY
    -- Apply Proposition 2.5 to obtain two antipodal minimal points `m ∈ M`, `m' ∈ N`.
    obtain ⟨M, N, m, m', hM, hN, hm, hm', hmm'⟩ :=
      hcls.prop_2_5_antipodal o' hcatY hunbY hirrY hbmY hnonEuclY hjoinY hdiamY
        hcocY hminY hnofixY hnorank1Y
    -- Helper: if `K` is a minimal set, `k ∈ K`, and `∠_T(z, k) = π`, then `GDualSet H o' z = K`.
    have hdual_of_antipode : ∀ {K : Set (GeodesicRay o')} (hK : IsBoundaryMinimalSet H o' K)
        {k z : GeodesicRay o'}, k ∈ K → titsAngle z k = Real.pi → GDualSet H o' z = K := by
      intro K hK k z hk hzk
      have hsub : GDualSet H o' z ⊆ K := by
        intro y hy
        obtain ⟨q, hqK, hsum⟩ :=
          lemma_2_1_radius hcatY hcocY.1 hK.2.1 hK.2.2.1 hy hk
        have h0 : titsAngle y q = 0 :=
          le_antisymm (by linarith) (titsAngle_nonneg y q)
        rwa [(titsAngle_eq_zero_iff y q).mp h0]
      exact hK.2.2.2 (GDualSet H o' z) hsub
        (lemma_2_1_dual_nonempty hcatY hcocY o' z)
        (lemma_2_1_dual_closed hcatY o' z)
        (lemma_2_1_dual_inv hcatY hcocY.1 o' z)
    have hdual_m : GDualSet H o' m = N := hdual_of_antipode hN hm' hmm'
    have hdual_m' : GDualSet H o' m' = M :=
      hdual_of_antipode hM hm (titsAngle_symm m m' ▸ hmm')
    have hM_ant : ∀ p ∈ M, ∀ q : GeodesicRay o', titsAngle p q = Real.pi → q ∈ N := by
      intro p hp q hpq
      have hdual_q : GDualSet H o' q = M :=
        hdual_of_antipode hM hp (titsAngle_symm p q ▸ hpq)
      have hqm : IsGDual H o' q m := by
        change m ∈ GDualSet H o' q; rwa [hdual_q]
      rw [← hdual_m]
      exact lemma_2_1_dual_symm hqm
    have hN_ant : ∀ q ∈ N, ∀ p : GeodesicRay o', titsAngle q p = Real.pi → p ∈ M := by
      intro q hq p hqp
      have hdual_p : GDualSet H o' p = N :=
        hdual_of_antipode hN hq (titsAngle_symm q p ▸ hqp)
      have hpm' : IsGDual H o' p m' := by
        change m' ∈ GDualSet H o' p; rwa [hdual_p]
      rw [← hdual_m']
      exact lemma_2_1_dual_symm hpm'
    let A : Set (GeodesicRay o') := M ∪ N
    have hA_ne : A.Nonempty := ⟨m, Or.inl hm⟩
    have hA_cl : IsClosed A := hM.2.1.union hN.2.1
    have hA_symm : IsSymmetricBoundarySet A := by
      rintro p (hpM | hpN) q hpq
      · exact Or.inr (hM_ant p hpM q hpq)
      · exact Or.inl (hN_ant p hpN q hpq)
    by_cases hA_univ : A = Set.univ
    · -- Case 1: `M ∪ N = ∂Y` forces `M = N = ∂Y` by connectedness, giving a rank-one line & isometry.
      have hmin_univ : IsBoundaryMinimalSet H o' Set.univ := by
        by_cases hinter : (M ∩ N).Nonempty
        · have hcl_inter : IsClosed (M ∩ N) := hM.2.1.inter hN.2.1
          have hinv_inter : IsBoundaryInvariant H o' (M ∩ N) :=
            fun g ξ ⟨h1, h2⟩ η hbdd => ⟨hM.2.2.1 g ξ h1 η hbdd, hN.2.2.1 g ξ h2 η hbdd⟩
          have hEqM : M ∩ N = M :=
            hM.2.2.2 (M ∩ N) Set.inter_subset_left hinter hcl_inter hinv_inter
          have hEqN : M ∩ N = N :=
            hN.2.2.2 (M ∩ N) Set.inter_subset_right hinter hcl_inter hinv_inter
          have hMN : M = N := hEqM.symm.trans hEqN
          have hM_univ : M = Set.univ := by
            rw [← hA_univ]; dsimp [A]; rw [hMN, Set.union_self]
          exact hM_univ ▸ hM
        · have hM_compl : M = Nᶜ := by
            ext x
            constructor
            · intro hxM hxN
              exact hinter ⟨x, hxM, hxN⟩
            · intro hxN
              have hxA : x ∈ M ∪ N := by
                change x ∈ A; rw [hA_univ]; trivial
              exact hxA.resolve_right hxN
          have hM_clopen : IsClopen M := ⟨hM.2.1, hM_compl ▸ hN.2.1.isOpen_compl⟩
          have hM_univ : M = Set.univ := IsClopen.eq_univ hM_clopen hM.1
          obtain ⟨y, hyN⟩ := hN.1
          exact False.elim (hinter ⟨y, hM_univ.symm ▸ Set.mem_univ y, hyN⟩)
      obtain ⟨c, hc_r1⟩ :=
        hcls.prop_2_6_minimal o' hcatY hunbY hirrY hbmY hnonEuclY hjoinY hdiamY
          hcocY hminY hnofixY hnorank1Y hmin_univ
      let ray_pos : GeodesicRay (c 0) :=
        ⟨fun t => c (t : ℝ), rfl, fun s t => hc_r1.1 (s : ℝ) (t : ℝ)⟩
      let ray_neg : GeodesicRay (c 0) :=
        ⟨fun t => c (-(t : ℝ)), by simp, fun s t => by
          rw [hc_r1.1, show -(s : ℝ) - -(t : ℝ) = -((s : ℝ) - (t : ℝ)) by ring, abs_neg]⟩
      obtain ⟨ξ, hξ⟩ := exists_asymptotic_ray_basepoint hcatY o' (c 0) ray_pos
      obtain ⟨η, hη⟩ := exists_asymptotic_ray_basepoint hcatY o' (c 0) ray_neg
      have hend : LineHasEndpoints c η ξ :=
        ⟨hc_r1.1,
          ⟨dist o' (c 0), fun t => by rw [dist_comm]; exact hξ t⟩,
          ⟨dist o' (c 0), fun t => by rw [dist_comm]; exact hη t⟩⟩
      have hdual_univ : GDualSet H o' η = Set.univ :=
        hmin_univ.2.2.2 (GDualSet H o' η) (Set.subset_univ _)
          (lemma_2_1_dual_nonempty hcatY hcocY o' η)
          (lemma_2_1_dual_closed hcatY o' η)
          (lemma_2_1_dual_inv hcatY hcocY.1 o' η)
      have hηξ_dual : IsGDual H o' η ξ := by
        change ξ ∈ GDualSet H o' η; rw [hdual_univ]; trivial
      exact False.elim (hnorank1Y (lemma_2_2_closing o' hcatY hcocY.1 hpub hc_r1 hend hηξ_dual))
    · -- Case 2: `M ∪ N ≠ ∂Y` is a nonempty proper closed symmetric subset; apply Proposition 2.8.
      rcases hcls.prop_2_8_symmetric o' hcatY hunbY hirrY hbmY hjoinY hcocY
          A hA_ne hA_univ hA_cl hA_symm with hj | hb
      · exact Or.inl (isNontrivialSphericalJoin_of_equiv E hE_angle hj)
      · exact Or.inr (isThickIrreducibleSphericalBuilding_of_equiv E hE_angle hb)

end WeakTitsCAT0.Stage2
