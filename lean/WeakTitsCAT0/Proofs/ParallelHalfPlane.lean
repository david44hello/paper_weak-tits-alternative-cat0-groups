-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Stage2Defs
public import WeakTitsCAT0.Proofs.VisualBoundary

/-!
# Local Proof of Half-Plane Transfer into Full-Boundary Closed Convex Subsets

Proves directly (without assuming `[CM15, Lem. 2.8]` in `BoundaryPublishedInputs`):
if `Y' ⊆ Y` is a closed geodesically convex subset with full visual boundary in a proper CAT(0)
space `Y`, and `c : ℝ → Y` is a geodesic line lying in `Y'` that bounds an isometrically embedded
Euclidean half-plane `f : ℝ × NNReal → Y` in `Y`, then the half-plane `f` itself lies entirely
inside `Y'`.
-/

@[expose] public section

namespace WeakTitsCAT0.Stage2

open Filter Topology

/-- Reversal of a geodesic segment `γ` from `x` to `y` is a geodesic segment from `y` to `x`. -/
private lemma isGeodesicSegment_rev {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) :
    IsGeodesicSegment y x (fun t => γ (1 - t)) := by
  refine ⟨by simpa using hγ.2.1, by simpa using hγ.1, fun s hs t ht => ?_⟩
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hγ.2.2 (1 - s) hs' (1 - t) ht', dist_comm]
  congr 1
  have : (1 - s) - (1 - t) = -(s - t) := by ring
  rw [this, abs_neg]

/-- Any geodesic ray `r` starting at `p` admits an asymptotic geodesic ray `ξ` starting at any
other basepoint `o`, with `dist (r t) (ξ t) ≤ dist o p` for all `t : NNReal`. -/
private lemma exists_asymptotic_ray_basepoint_aux {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) (o p : Y) (r : GeodesicRay p) :
    ∃ ξ : GeodesicRay o, ∀ t : NNReal, dist (r t) (ξ t) ≤ dist o p := by
  have hinf : Tendsto (fun n : ℕ => dist o (r (n : NNReal))) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + dist o p)
    refine ⟨N, fun n hn => ?_⟩
    have hrn : dist p (r (n : NNReal)) = (n : ℝ) := by
      have h := r.dist_eq (n : NNReal) 0
      rw [r.map_zero', dist_comm] at h
      simpa using h
    have htri := dist_triangle p o (r (n : NNReal))
    rw [dist_comm p o, hrn] at htri
    have hnR : B + dist o p < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    linarith
  obtain ⟨φ, ξ, hφ_mono, hξ_tend⟩ := Boundary.exists_tendstoRay_subseq hcat hinf
  refine ⟨ξ, fun t => ?_⟩
  rw [Boundary.tendstoRay_iff_rayProj hcat] at hξ_tend
  have hpt : Tendsto (fun n => dist (r t) (Boundary.rayProj hcat o (r (φ n : NNReal)) t))
      atTop (nhds (dist (r t) (ξ t))) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp (hξ_tend.2 t)
  have hlim_rhs : Tendsto (fun n : ℕ => dist o p + (t : ℝ) * dist o p / (φ n : ℝ))
      atTop (nhds (dist o p)) := by
    have hφ_inf : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    have hzero : Tendsto (fun n : ℕ => (t : ℝ) * dist o p / (φ n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hφ_inf
    simpa using tendsto_const_nhds.add hzero
  have hev : ∀ᶠ n : ℕ in atTop,
      dist (r t) (Boundary.rayProj hcat o (r (φ n : NNReal)) t) ≤
        dist o p + (t : ℝ) * dist o p / (φ n : ℝ) := by
    have hbig : ∀ᶠ n : ℕ in atTop, (t : ℝ) + dist o p + 1 ≤ (φ n : ℝ) := by
      have hφ_inf : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      exact hφ_inf.eventually_ge_atTop ((t : ℝ) + dist o p + 1)
    filter_upwards [hbig] with n hn
    set N : NNReal := (φ n : NNReal)
    have hN_coe : (N : ℝ) = (φ n : ℝ) := by simp [N]
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℝ) ≤ dist o p := dist_nonneg
      linarith [hN_coe]
    have ht_le_N : (t : ℝ) ≤ (N : ℝ) := by
      have : (0 : ℝ) ≤ dist o p := dist_nonneg
      linarith [hN_coe]
    have hd_pN : dist p (r N) = (N : ℝ) := by
      have h := r.dist_eq N 0
      rw [r.map_zero', dist_comm] at h
      simpa using h
    have hd_oN_ge : (t : ℝ) + 1 ≤ dist o (r N) := by
      have htri := dist_triangle p o (r N)
      rw [dist_comm p o, hd_pN] at htri
      linarith [hN_coe]
    have hd_oN_pos : 0 < dist o (r N) := by linarith
    have hd_oN_diff : |dist o (r N) - (N : ℝ)| ≤ dist o p := by
      have h1 := dist_triangle o p (r N)
      have h2 := dist_triangle p o (r N)
      rw [dist_comm p o] at h2
      rw [hd_pN] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let u : ℝ := (t : ℝ) / (N : ℝ)
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht_nn hN_pos.le, (div_le_one hN_pos).mpr ht_le_N⟩
    have h1u_mem : 1 - u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hu_mem.2], by linarith [hu_mem.1]⟩
    let σ : ℝ → Y := fun s => r (Real.toNNReal (s * (N : ℝ)))
    have hσ_seg : IsGeodesicSegment p (r N) σ := by
      refine ⟨?_, ?_, fun s hs v hv => ?_⟩
      · simp [σ, r.map_zero']
      · simp [σ]
      · dsimp only [σ]
        rw [r.dist_eq, Real.coe_toNNReal _ (mul_nonneg hs.1 hN_pos.le),
          Real.coe_toNNReal _ (mul_nonneg hv.1 hN_pos.le), ← sub_mul, abs_mul,
          abs_of_nonneg hN_pos.le, hd_pN]
    have hσu : σ u = r t := by
      have huN : u * (N : ℝ) = (t : ℝ) := div_mul_cancel₀ (t : ℝ) hN_pos.ne'
      have hmk : Real.toNNReal (u * (N : ℝ)) = t := by
        ext; rw [huN, Real.coe_toNNReal _ ht_nn]
      simp [σ, hmk]
    let γo := Boundary.geoSeg hcat o (r N)
    have hγo_seg : IsGeodesicSegment o (r N) γo := Boundary.geoSeg_spec hcat o (r N)
    have hcat_cmp : dist (σ u) (γo u) ≤ (1 - u) * dist p o := by
      have h := Boundary.cat0_dist_le_mul hcat (isGeodesicSegment_rev hσ_seg)
        (isGeodesicSegment_rev hγo_seg) h1u_mem
      simpa using h
    have h1u_le : (1 - u) * dist p o ≤ dist o p := by
      rw [dist_comm p o]
      nlinarith [hu_mem.1, dist_nonneg (x := o) (y := p)]
    let v : ℝ := (t : ℝ) / dist o (r N)
    have hv_le1 : v ≤ 1 := (div_le_one hd_oN_pos).mpr (by linarith)
    have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht_nn hd_oN_pos.le, hv_le1⟩
    have hproj_eq : Boundary.rayProj hcat o (r N) t = γo v := by
      rw [Boundary.rayProj, min_eq_right hv_le1]
    have hdist_uv : dist (γo u) (γo v) = |u - v| * dist o (r N) :=
      hγo_seg.2.2 u hu_mem v hv_mem
    have huv_bound : |u - v| * dist o (r N) ≤ (t : ℝ) * dist o p / (N : ℝ) := by
      have heq : (u - v) * dist o (r N) = (t : ℝ) * (dist o (r N) - (N : ℝ)) / (N : ℝ) := by
        dsimp only [u, v]
        field_simp [hN_pos.ne', hd_oN_pos.ne']
      calc |u - v| * dist o (r N)
          = |(u - v) * dist o (r N)| := by rw [abs_mul, abs_of_pos hd_oN_pos]
        _ = |(t : ℝ) * (dist o (r N) - (N : ℝ)) / (N : ℝ)| := by rw [heq]
        _ = (t : ℝ) * |dist o (r N) - (N : ℝ)| / (N : ℝ) := by
            rw [abs_div, abs_mul, abs_of_nonneg ht_nn, abs_of_pos hN_pos]
        _ ≤ (t : ℝ) * dist o p / (N : ℝ) := by gcongr
    rw [hproj_eq, ← hσu, ← hN_coe]
    calc dist (σ u) (γo v)
        ≤ dist (σ u) (γo u) + dist (γo u) (γo v) := dist_triangle _ _ _
      _ ≤ dist o p + (t : ℝ) * dist o p / (N : ℝ) := by
          linarith [hcat_cmp, h1u_le, hdist_uv, huv_bound]
  exact le_of_tendsto_of_tendsto hpt hlim_rhs hev

/-- Local proof of the half-plane parallel-set transfer (`[CM15, Lem. 2.8]` consequence):
if `Y' ⊆ Y` is closed, geodesically convex, and has full visual boundary in a proper CAT(0)
space `Y`, and a geodesic line `c` in `Y'` bounds an isometrically embedded Euclidean half-plane
`f : ℝ × NNReal → Y`, then the entire half-plane `f` lies inside `Y'`. -/
theorem parallel_set_half_plane_proof {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (y₀ : Y) (hcat : IsCAT0 Y) (Y' : Set Y)
    (hY'_cl : IsClosed Y') (hY'_conv : IsGeodesicallyConvex Y')
    (hY'_full : HasFullBoundarySubset y₀ Y')
    (c : ℝ → Y) (hc_in : ∀ t : ℝ, c t ∈ Y')
    (f : ℝ × NNReal → Y)
    (hf_dist : ∀ p q : ℝ × NNReal,
      dist (f p) (f q) = Real.sqrt ((p.1 - q.1) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2))
    (hf_zero : ∀ t : ℝ, f (t, 0) = c t) :
    ∀ p : ℝ × NNReal, f p ∈ Y' := by
  rintro ⟨t₀, s₀⟩
  let r : GeodesicRay (c t₀) := {
    toFun := fun s => f (t₀, s)
    map_zero' := hf_zero t₀
    dist_eq := fun s₁ s₂ => by
      rw [hf_dist]
      simp [Real.sqrt_sq_eq_abs]
  }
  obtain ⟨ξ, hξ⟩ := exists_asymptotic_ray_basepoint_aux hcat y₀ (c t₀) r
  obtain ⟨y₁, η, hη_in, C, hC⟩ := hY'_full ξ
  let M : ℝ := dist y₀ (c t₀) + max C 0
  have hbd : ∀ s : NNReal, dist (r s) (η s) ≤ M := fun s => by
    calc dist (r s) (η s)
        ≤ dist (r s) (ξ s) + dist (ξ s) (η s) := dist_triangle _ _ _
      _ ≤ dist y₀ (c t₀) + C := add_le_add (hξ s) (hC s)
      _ ≤ M := add_le_add le_rfl (le_max_left C 0)
  rw [← hY'_cl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hs₀_nn : (0 : ℝ) ≤ (s₀ : ℝ) := NNReal.coe_nonneg s₀
  let S_real : ℝ := max ((s₀ : ℝ) + 1) ((s₀ : ℝ) * (M + 1) / ε + 1)
  have hS_pos : 0 < S_real := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let S : NNReal := ⟨S_real, hS_pos.le⟩
  have hS_coe : (S : ℝ) = S_real := rfl
  have hS_pos' : (0 : ℝ) < (S : ℝ) := hS_pos
  have hs₀_le_S : (s₀ : ℝ) ≤ (S : ℝ) := by
    rw [hS_coe]
    linarith [le_max_left ((s₀ : ℝ) + 1) ((s₀ : ℝ) * (M + 1) / ε + 1)]
  let u : ℝ := (s₀ : ℝ) / (S : ℝ)
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs₀_nn hS_pos'.le, (div_le_one hS_pos').mpr hs₀_le_S⟩
  let σ : ℝ → Y := fun v => r (Real.toNNReal (v * (S : ℝ)))
  have hd_rS : dist (c t₀) (r S) = (S : ℝ) := by
    have h := r.dist_eq S 0
    rw [r.map_zero', dist_comm] at h
    simpa using h
  have hσ_seg : IsGeodesicSegment (c t₀) (r S) σ := by
    refine ⟨?_, ?_, fun v₁ hv₁ v₂ hv₂ => ?_⟩
    · simp [σ, r.map_zero']
    · simp [σ]
    · dsimp only [σ]
      rw [r.dist_eq, Real.coe_toNNReal _ (mul_nonneg hv₁.1 hS_pos'.le),
        Real.coe_toNNReal _ (mul_nonneg hv₂.1 hS_pos'.le), ← sub_mul, abs_mul,
        abs_of_nonneg hS_pos'.le, hd_rS]
  have hσu : σ u = r s₀ := by
    have huS : u * (S : ℝ) = (s₀ : ℝ) := div_mul_cancel₀ (s₀ : ℝ) hS_pos'.ne'
    have hmk : Real.toNNReal (u * (S : ℝ)) = s₀ := by
      ext; rw [huS, Real.coe_toNNReal _ hs₀_nn]
    simp [σ, hmk]
  let γ := Boundary.geoSeg hcat (c t₀) (η S)
  have hγ_seg : IsGeodesicSegment (c t₀) (η S) γ := Boundary.geoSeg_spec hcat (c t₀) (η S)
  refine ⟨γ u, hY'_conv (c t₀) (hc_in t₀) (η S) (hη_in S) γ hγ_seg u hu_mem, ?_⟩
  have hcat_le : dist (σ u) (γ u) ≤ u * dist (r S) (η S) :=
    Boundary.cat0_dist_le_mul hcat hσ_seg hγ_seg hu_mem
  rw [hσu] at hcat_le
  have hbound1 : u * dist (r S) (η S) ≤ (s₀ : ℝ) * (M + 1) / (S : ℝ) := by
    dsimp only [u]
    rw [div_mul_eq_mul_div]
    gcongr
    linarith [hbd S]
  have hbound2 : (s₀ : ℝ) * (M + 1) / (S : ℝ) < ε := by
    rw [div_lt_iff₀ hS_pos']
    have hS_ge : (s₀ : ℝ) * (M + 1) / ε + 1 ≤ (S : ℝ) :=
      le_max_right ((s₀ : ℝ) + 1) ((s₀ : ℝ) * (M + 1) / ε + 1)
    have hmul : ((s₀ : ℝ) * (M + 1) / ε + 1) * ε ≤ (S : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hS_ge hε.le
    have hsimp : ((s₀ : ℝ) * (M + 1) / ε + 1) * ε = (s₀ : ℝ) * (M + 1) + ε := by
      field_simp [hε.ne']
    linarith
  exact lt_of_le_of_lt (hcat_le.trans hbound1) hbound2

end WeakTitsCAT0.Stage2
